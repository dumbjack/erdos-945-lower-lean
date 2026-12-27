# Erdős Problem 945 (Lower Bound) — Erdős–Mirsky Theorem (Lean 4)

A complete, self-contained Lean 4 formalization of the **Erdős–Mirsky (1952) lower bound** for **Erdős Problem 945** (`Erdos945.erdos_945.variants.lower_bound` from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)), formalized by **Gemini Neon** (author/maintainer: **Hong Haomiao (洪浩淼)**, `@dumbjack`).

## Theorem Statement

Let $\tau(n) = d(n)$ denote the number of positive divisors of $n$, and let $F(x)$ be the maximal $k \in \mathbb{N}$ such that there exists $n \in \mathbb{N}$ with $n + k \le x$ and $\tau$ injective on $(n, n + k] \cap \mathbb{N}$. Erdős and Mirsky (1952) proved that

$$F(x) \gg \frac{\sqrt{\log x}}{\log \log x}.$$

In Lean 4 (`Challenge.lean` / `Solution.lean`):

```lean
theorem erdos_945.variants.lower_bound :
    (fun (x : ℕ) => (log x).sqrt /(log x).log) =O[atTop] fun (n : ℕ) => (F n : ℝ)
```

## Proof Overview

`Solution.lean` (1,013 lines, zero `sorry`, strictly standard axioms) proves the theorem from scratch on top of Mathlib:

1. **Elementary Chebyshev Prime Lower Bound (`centralBinom_lower`, `centralBinom_upper`, `chebyshev_primes_lower`, `exists_prime_pairs`)**: Using $\frac{4^m}{2m+1} \le \binom{2m}{m} \le (2m)^{\pi(2m)}$, establishes $\pi(2m) \ge \frac{m \log 2}{\log(2m)}$ for $m \ge 16$, and extracts for $k \ge 20$ and $B = 40k(\lfloor \log_2 k \rfloor + 2)$ two injective families of primes $p_j, q_j \le B$ ($j \in \operatorname{Fin} k$) with $q_j > k$.
2. **CRT Congruence Construction (`crt_finset`)**: Solves the simultaneous congruences $n_0 + (j + 1) \equiv p_j^{q_j - 1} \pmod{p_j^{q_j}}$ for $j \in \operatorname{Fin} k$, giving $0 \le n_0 < M = \prod_{j < k} p_j^{q_j}$.
3. **Arithmetic-Progression Sieve (`card_filter_dvd_ap`, `sum_inv_sq_le_one`, `exists_distinct_tau_block`)**: Over $t \in [0, N')$ with $N' = \lfloor (x - k)/M \rfloor - 1$, bounds the count of bad shifts $t$ where some prime $r \notin \{p_0, \dots, p_{k-1}\}$ satisfies $r^{q_j - 1} \mid n_0 + tM + i + 1$ for $i \ne j$ (forcing $r \le x^{1/19}$). By the union bound and $\sum_{r \ge 2} r^{-2} \le 1$, the bad set has cardinality $< N'$, yielding a good shift $t$ for which $q_j \mid \tau(n + j + 1)$ and $q_j \nmid \tau(n + i + 1)$ for all $i \ne j$, hence $\tau$ is injective on $(n, n + k]$ and $k \le F(x)$.
4. **Asymptotic Assembly (`erdos_945.variants.lower_bound`)**: Sets $k = \lfloor \sqrt{\log x} / (50 \log \log x) \rfloor$, verifies $M \le \lfloor \sqrt{x} \rfloor$ and $16 k^2 (\lfloor x^{1/19} \rfloor + 1) < \lfloor \sqrt{x} \rfloor$ eventually in `atTop`, and concludes `=O[atTop]` with explicit constant $100$.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` — 0 errors, 0 warnings in `Solution.lean`, 0 `sorry`
- **Axioms**: `#print axioms Erdos945.erdos_945.variants.lower_bound` → `[propext, Classical.choice, Quot.sound]`
- **Signature Parity**: `set_option pp.all true` comparison of all shared definitions (`Erdos945.τ`, `Erdos945.F`) and `@Erdos945.erdos_945.variants.lower_bound` between `Challenge` and `Solution` yields 0 diff.

## References

- P. Erdős and L. Mirsky, *The distribution of values of the divisor function $d(n)$*, Proc. London Math. Soc. (3) **2** (1952), 257–271.
- Problem statement source: [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/945.lean).

## Attribution & License

- **Formalized by**: Gemini Neon
- **Author / Maintainer**: Hong Haomiao (洪浩淼) (`@dumbjack`)
- **License**: Apache-2.0
