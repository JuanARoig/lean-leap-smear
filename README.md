# Leap smear in Lean 4

[![Verify](https://github.com/JuanARoig/lean-leap-smear/actions/workflows/ci.yml/badge.svg)](https://github.com/JuanARoig/lean-leap-smear/actions/workflows/ci.yml)
[![Lean 4.37.1](https://img.shields.io/badge/Lean-4.37.1-315c83)](lean-toolchain)
[![MITNC-1.0](https://img.shields.io/badge/license-MITNC--1.0-86432c)](LICENSE)

**Can a clock absorb a leap second without ever stopping or repeating a reading?**
Yes, if it keeps exact time as a rational number. Round down to whole nanoseconds
and even the first two ticks of a positive smear give the same reading.

This project implements [Google's proposed 24-hour linear smear](https://developers.google.com/time/smear)
and proves that it makes the smallest possible worst-case change to clock speed
among clocks that agree at both UTC noons. It also proves that any clock matching
that bound must follow the same straight line between those noons.

![Smeared midnight comes half an SI second before UTC midnight for a positive leap and half a second after it for a negative leap.](midnight.svg)

## Two ways to measure half a second

Start both clocks at zero at the first UTC noon. A positive leap adds a second
to the time until the next noon. A hypothetical negative leap removes one.
The smeared clock always advances by 86,400 displayed seconds.

| Event | Elapsed SI seconds between noons | Smeared midnight, in elapsed seconds | UTC midnight, in elapsed seconds | Smeared clock at UTC midnight |
| --- | ---: | ---: | ---: | ---: |
| Positive leap | 86,401 | 43,200.5 | 43,201 | 43,200 / 86,401 s ahead |
| Negative leap | 86,399 | 43,199.5 | 43,199 | 43,200 / 86,399 s behind |

The two clocks **reach midnight** exactly half an SI second apart. But the
**difference between their readings** at UTC midnight depends on how fast the
smeared clock runs during that half second. The maximum absolute difference
on ordinary UTC labels is about 0.499994213 s for insertion and 0.500005787 s
for deletion. Both maxima occur at UTC midnight.

An ordinary label has seconds numbered 00 through 59. During an inserted
`23:59:60`, the conversion still works, but `offset` returns `none` because
that label has no separate slot on an ordinary clock. A negative leap skips
`23:59:59` altogether.

## Try it

Install [Lean via elan](https://lean-lang.org/install/). The project pins the
toolchain and has no external package dependencies.

```sh
git clone https://github.com/JuanARoig/lean-leap-smear.git
cd lean-leap-smear
lake build
lake exe smear positive forward 43200.5
```

The result is `43200`. Halfway through the inserted second, the smeared clock
already reads midnight. Use integers, finite decimals or fractions measured
from the first noon. The [command line](Main.lean) prints exact answers.

| Arguments after `lake exe smear` | Output | Meaning |
| --- | --- | --- |
| `positive inverse 43200` | `86401/2` | Elapsed SI seconds at smeared midnight |
| `positive offset 43200` | `inserted second (23:59:60 UTC)` | Start of the extra UTC label |
| `positive offset 43201` | `43200/86401` | Signed offset at UTC midnight |
| `negative offset 43199` | `-43200/86399` | Signed offset at UTC midnight |
| `negative forward 1/3` | `28800/86399` | Smeared reading after one third of an SI second |

## Why the linear rule is optimal

Let $T$ be the elapsed time between the two noons. Inside the window the clock
reads $f(t) = 86400t/T$. Outside it runs at normal speed and agrees with UTC.

The definition `RateBound f ε` constrains the average speed on **every** interval
with rational endpoints $x < y$, including intervals crossing either noon.

$$
1 - \varepsilon \le \frac{f(y)-f(x)}{y-x} \le 1 + \varepsilon
$$

Across the full window, the clock must gain or lose one second. This forces
$\varepsilon \ge 1/T$. The linear rule attains that bound, less than 12 parts
per million for either sign. To see why it is unique inside the window, split
the interval at any instant. If one part makes up less than its share of the
second, the other must exceed the bound.

## Proofs and checks

[LeapSmear.lean](LeapSmear.lean) contains 23 named theorems and imports only
Lean's core library. The proofs cover one isolated event and all rational times.

| Result | Key theorems |
| --- | --- |
| Agreement with UTC outside the window and at both noons | `synchronized`, `noon_to_noon` |
| Exact conversion in both directions | `unsmear_smear`, `smear_unsmear` |
| Strict order and continuity across both joins | `strictly_increasing`, `lipschitz` |
| Smallest possible uniform rate error and uniqueness inside the window | `smear_rate_bound`, `rate_lower_bound`, `optimal_unique` |
| Exact maximum offset on ordinary labels | `offset_bound`, `midnight_offset`, `sharp_offset`, `half_second_comparison` |
| Flooring loses less than one tick and preserves weak order | `rounding_error`, `ticks_nondecreasing` |
| No inverse can recover every input nanosecond after flooring a positive smear | `nanosecond_collision`, `no_tick_inverse` |

Run `lake test` for the [executable checks](Tests.lean). They compare the
conversion to a second formula that accumulates a one-second correction,
test both round trips and check the offset bound. The 345,630 samples include
every half second across both windows and probes one nanosecond from the
boundaries. Additional checks reproduce readings from Google's example.

For the full Linux check used by GitHub Actions, run `bash verify.sh`.
The [script](verify.sh) builds the project, runs the tests, exercises the CLI,
[audits axiom dependencies](Audit.lean) and replays the proofs. The audit allows
only `propext`, `Classical.choice` and `Quot.sound`. Con-Ron, Con-Leche and
Nanoda also check the exported proofs and their dependencies.

## Scope and sources

The caller supplies the leap sign and time relative to noon. The formal claims
cover the mathematical model. Calendar lookup, network synchronization, physical
clock behavior, the CLI parser and production implementations are outside the proofs.

- [Google Public NTP, Leap Smear](https://developers.google.com/time/smear) gives the
  noon-to-noon rule and an illustrative positive leap.
- [NIST, Leap Seconds FAQs](https://www.nist.gov/pml/time-and-frequency-division/leap-seconds-faqs)
  explains UTC and leap seconds.
- [Dating of events in the vicinity of a leap second, Appendix I](https://tf.nist.gov/general/pdf/177.pdf#page=61)
  describes UTC labels for both signs.

## License

Copyright © 2026 Juan Andres Roig. This project uses the
[MIT + NO CLAUDE License (MITNC-1.0)](LICENSE), a source-available license
with an exclusion for Anthropic and related parties. See the
[original license template](https://github.com/the-shop/mitnc).
