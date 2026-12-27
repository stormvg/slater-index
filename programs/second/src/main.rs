// SPDX-License-Identifier: Apache-2.0
//! Second program for the Slater index of tournaments on n = 2q vertices; it shares no code with halves.cpp (see README.md).
//! See search.rs for the method.

mod cube;
mod index;
mod runner;
mod search;
mod tests;
mod tour;

use std::time::Instant;

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let word = |i: usize| a.get(i).map(|s| s.as_str()).unwrap_or("");
    let num = |i: usize, d: usize| a.get(i).map_or(d, |s| s.parse().expect("number expected"));
    let clock = Instant::now();
    match word(0) {
        // run <n> <target> <log> [threads] [Q-types per block]
        "run" => {
            let n = num(1, 0);
            assert!(n % 2 == 0 && (6..=18).contains(&n));
            let pr = search::Problem::new(n / 2, num(2, 0) as i32);
            runner::run_logged(&pr, num(4, 4), num(5, if n == 18 { 25 } else { 1 }), word(3));
        }
        // recheck <log> [threads] [step]: run every step-th finished block again
        "recheck" => runner::recheck(word(1), num(2, 4), num(3, 1)),
        // report <log>: add up a log, re-check and classify what was found
        "report" => {
            let (complete, c) = runner::summary(word(1));
            if let Some(t) = c.found.first() {
                let target = c.found.iter().map(index::index).min().unwrap() as i32;
                if complete {
                    let k = tests::classes(&c.found, t.n / 2, target);
                    println!("classes found: {}, with reversals: {}", k.found.len(), k.both.len());
                    for t in &k.both {
                        println!("   {} index {} group {}", t.text(), index::index(t), tour::canon(t).aut);
                    }
                }
            }
        }
        // time <n> <target> <first Q-type> <last> : for measurements only
        "time" => {
            let pr = search::Problem::new(num(1, 0) / 2, num(2, 0) as i32);
            let mut w = search::Worker::new(&pr);
            let t0 = Instant::now();
            for i in num(3, 0)..=num(4, 0) {
                w.run_q(i);
            }
            println!("{} pairs, partial {:?}, {:.3} s", w.count.pairs, w.count.partial, t0.elapsed().as_secs_f64());
        }
        "test-index" => tests::index_routines(),
        "test-lists" => tests::lists(word(1)),
        "test-small" => tests::small_cases(),
        "test-ten" => tests::ten(),
        "test-bounds" => {
            tests::kernel(400);
            tests::inequality(4, 300);
            tests::inequality(5, 300);
            tests::inequality(6, 200);
            tests::inequality(7, 100);
            tests::inequality(8, 20);
            tests::inequality(9, 20);
            tests::planted(3, 3000, 40);
            tests::planted(4, 3000, 100);
            tests::planted(5, 3000, 200);
            tests::planted(6, 2000, 300);
            tests::planted(7, 600, 300);
            tests::planted(8, 60, 200);
            tests::planted(9, num(1, 6), 60);
        }
        "test-audit" => {
            tests::audited(4, 7, 40, 40, 1);
            tests::audited(5, 14, 40, 40, 1);
            tests::audited(6, 22, 60, 20, 10);
            tests::audited(7, 32, 60, 20, 20);
            tests::audited(7, 31, 30, 10, 300);
            tests::audited(8, 42, 20, 10, 100);
            tests::audited(9, 56, 40, 40, 100);
        }
        _ => {
            println!("run <n> <target> <log> [threads] [Q-types per block] | report <log> | recheck <log> [threads] [step]");
            println!("test-index | test-lists <dir> | test-small | test-ten < list | test-bounds | test-audit");
            return;
        }
    }
    println!("time {:.1} s", clock.elapsed().as_secs_f64());
}
