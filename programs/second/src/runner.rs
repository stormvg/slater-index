// SPDX-License-Identifier: Apache-2.0
//! Runs the search in blocks of Q's on several threads and keeps a log.
//!
//! One line per finished block:
//!   B <block> <pairs> <vectors> <started> <rows> <partial> <good> <found> <seconds> ok
//! preceded, in the same write, by one line "T <block> <tournament>" per completion
//! found. A run started again with the same log skips the finished blocks; lines of
//! blocks without a complete B line are ignored.

use crate::search::*;
use crate::tour::Tour;
use std::collections::BTreeMap;
use std::fs::{File, OpenOptions};
use std::io::Write;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

/// All blocks without a log.
pub fn run_all(pr: &Problem, threads: usize) -> Counts {
    let number = pr.number_of_q();
    let next = AtomicUsize::new(0);
    let sum = Mutex::new(Counts::default());
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| {
                let mut w = Worker::new(pr);
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    if i >= number {
                        break;
                    }
                    w.run_q(i);
                }
                sum.lock().unwrap().add(std::mem::take(&mut w.count));
            });
        }
    });
    sum.into_inner().unwrap()
}

fn list(x: &[u64]) -> String {
    x.iter().map(|y| y.to_string()).collect::<Vec<_>>().join(",")
}
fn unlist(s: &str) -> Option<[u64; 10]> {
    let v: Vec<u64> = s.split(',').map(|y| y.parse().ok()).collect::<Option<_>>()?;
    v.try_into().ok()
}

/// The finished blocks of a log and the tournaments found in them.
pub fn read_log(name: &str, header: Option<&str>) -> (String, BTreeMap<usize, Counts>) {
    let text = std::fs::read_to_string(name).unwrap_or_default();
    let first = text.lines().next().unwrap_or("").to_string();
    if let Some(h) = header {
        assert!(first.is_empty() || first == h, "this log belongs to another run:\n{}\n{}", first, h);
    }
    let mut done: BTreeMap<usize, Counts> = BTreeMap::new();
    let mut before: Vec<(&str, &str)> = vec![]; // T lines since the last B line
    for l in text.lines() {
        let w: Vec<&str> = l.split(' ').collect();
        if w[0] == "T" && w.len() == 3 {
            before.push((w[1], w[2]));
        }
        if w[0] == "B" && w.len() == 11 && w[10] == "ok" {
            let block: usize = w[1].parse().unwrap();
            // the T lines of this block stand directly before its B line; earlier ones
            // are left over from a write that was cut off
            let number: usize = w[8].parse().unwrap();
            let own = before.split_off(before.len() - number);
            assert!(own.iter().all(|t| t.0 == w[1]), "block {}", block);
            before.clear();
            let c = Counts {
                pairs: w[2].parse().unwrap(),
                vectors: w[3].parse().unwrap(),
                started: w[4].parse().unwrap(),
                rows: unlist(w[5]).unwrap(),
                partial: unlist(w[6]).unwrap(),
                good: unlist(w[7]).unwrap(),
                found: own.iter().map(|t| Tour::parse(t.1)).collect(),
            };
            assert!(done.insert(block, c).is_none(), "block {} is there twice", block);
        }
    }
    (first, done)
}

/// The run with a log. `size` = number of Q's in a block.
pub fn run_logged(pr: &Problem, threads: usize, size: usize, log: &str) {
    let number = pr.number_of_q();
    let blocks = (number + size - 1) / size;
    let header = format!(
        "# n={} target={} Q-types={} block-size={} blocks={} pairs={}",
        2 * pr.q, pr.t, number, size, blocks, pr.number_of_pairs()
    );
    let (first, done) = read_log(log, Some(&header));
    let mut file = OpenOptions::new().create(true).append(true).open(log).unwrap();
    // a killed run may have left an unfinished last line
    file.write_all(if first.is_empty() { format!("{}\n", header) } else { "\n".into() }.as_bytes()).unwrap();
    println!("{}", header);
    println!("blocks finished before: {}", done.len());
    let clock = Instant::now();
    let next = AtomicUsize::new(0);
    let out: Mutex<(File, usize)> = Mutex::new((file, done.len()));
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| {
                let mut w = Worker::new(pr);
                loop {
                    let b = next.fetch_add(1, Ordering::Relaxed);
                    if b >= blocks {
                        break;
                    }
                    if done.contains_key(&b) {
                        continue;
                    }
                    let t0 = Instant::now();
                    for i in b * size..((b + 1) * size).min(number) {
                        w.run_q(i);
                    }
                    let c = std::mem::take(&mut w.count);
                    let mut s = String::new();
                    for t in &c.found {
                        s += &format!("T {} {}\n", b, t.text());
                    }
                    s += &format!(
                        "B {} {} {} {} {} {} {} {} {:.2} ok\n",
                        b, c.pairs, c.vectors, c.started, list(&c.rows), list(&c.partial), list(&c.good), c.found.len(),
                        t0.elapsed().as_secs_f64()
                    );
                    let mut o = out.lock().unwrap();
                    o.0.write_all(s.as_bytes()).unwrap();
                    o.0.sync_data().unwrap();
                    o.1 += 1;
                    if o.1 % 50 == 0 {
                        println!("{} of {} blocks, {:.0} s", o.1, blocks, clock.elapsed().as_secs_f64());
                    }
                }
            });
        }
    });
    drop(out);
    let (complete, _) = summary(log);
    assert!(complete, "the log is not complete");
}

/// Runs finished blocks of a log again (every `step`-th one) and compares all counts.
pub fn recheck(log: &str, threads: usize, step: usize) {
    let (header, done) = read_log(log, None);
    let pr = Problem::new(value(&header, "n") as usize / 2, value(&header, "target") as i32);
    let size = value(&header, "block-size") as usize;
    let number = pr.number_of_q();
    let list: Vec<(&usize, &Counts)> = done.iter().filter(|x| x.0 % step == 0).collect();
    println!("{}\n{} of the {} finished blocks are repeated", header, list.len(), done.len());
    let next = AtomicUsize::new(0);
    std::thread::scope(|sc| {
        for _ in 0..threads {
            sc.spawn(|| {
                let mut w = Worker::new(&pr);
                loop {
                    let k = next.fetch_add(1, Ordering::Relaxed);
                    if k >= list.len() {
                        break;
                    }
                    let (b, old) = list[k];
                    for i in b * size..((b + 1) * size).min(number) {
                        w.run_q(i);
                    }
                    let new = std::mem::take(&mut w.count);
                    assert!(new == *old, "block {} gives other counts", b);
                    if k % 50 == 49 {
                        println!("{} blocks done", k + 1);
                    }
                }
            });
        }
    });
    println!("all counts are the same");
}

fn value(header: &str, key: &str) -> u64 {
    let k = format!("{}=", key);
    header.split(' ').find_map(|w| w.strip_prefix(k.as_str())).unwrap().parse().unwrap()
}

/// Adds up a log and checks that it is complete.
pub fn summary(log: &str) -> (bool, Counts) {
    let (header, done) = read_log(log, None);
    let mut sum = Counts::default();
    let blocks = value(&header, "blocks") as usize;
    let all_there = (0..blocks).all(|b| done.contains_key(&b)) && done.len() == blocks;
    for (_, c) in done {
        sum.add(c);
    }
    let complete = all_there && sum.pairs == value(&header, "pairs");
    println!("== {} ==", log);
    println!("{}", header);
    println!("all blocks finished and all admissible pairs treated: {}", complete);
    println!("pairs of halves: {}", sum.pairs);
    println!("pairs with a gap vector: {}, of these with a possible row for every vertex: {}", sum.vectors, sum.started);
    println!("rows tried, by number of vertices of P placed before: {:?}", sum.rows);
    println!("partial tournaments tested: {:?}, together {}", sum.partial, sum.partial.iter().sum::<u64>());
    println!("partial tournaments that passed: {:?}", sum.good);
    println!("completions with index at least {} found: {}", value(&header, "target"), sum.found.len());
    (complete, sum)
}
