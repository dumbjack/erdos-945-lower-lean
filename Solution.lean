/-
Copyright 2026 Hong Haomiao (洪浩淼).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Erdős Problem 945 — Erdős–Mirsky Lower Bound (1952)

Formalization by **Gemini Neon** (maintainer: Hong Haomiao / 洪浩淼, `@dumbjack`) of
`Erdos945.erdos_945.variants.lower_bound` from `google-deepmind/formal-conjectures`:

Let $F(x)$ be the largest $k$ such that there exist $n + 1, \dots, n + k \le x$ with
$\tau(n + 1), \dots, \tau(n + k)$ pairwise distinct. Then
$$\frac{(\log x)^{1/2}}{\log \log x} \ll F(x).$$

## References
- P. Erdős and L. Mirsky, *The distribution of values of the divisor function $d(n)$*,
  Proc. London Math. Soc. (3) **2** (1952), 257–271.
-/

@[expose] public section

open Filter Real

namespace Erdos945

abbrev τ  := fun (n : ℕ) => n.divisors.card

noncomputable def F (x : ℝ) : ℕ :=
  sSup {k | ∃ (n : ℕ), n + k ≤ x ∧ (Set.Ioc n (n + k)).InjOn τ}

section Proof

open scoped Classical

private lemma le_F_of_injOn {x n k : ℕ} (hbound : n + k ≤ x)
    (hinj : (Set.Ioc n (n + k)).InjOn τ) : k ≤ F (x : ℝ) := by
  have hbdd : BddAbove {j : ℕ | ∃ m : ℕ, (m : ℝ) + (j : ℝ) ≤ (x : ℝ) ∧ (Set.Ioc m (m + j)).InjOn τ} := by
    refine ⟨x, ?_⟩
    rintro j ⟨m, hm, _⟩
    have h1 : (j : ℝ) ≤ (x : ℝ) := by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    exact_mod_cast h1
  refine le_csSup hbdd ⟨n, ?_, hinj⟩
  exact_mod_cast hbound

private def primesUpTo (M : ℕ) : Finset ℕ :=
  (Finset.range (M + 1)).filter Nat.Prime

private lemma centralBinom_lower (m : ℕ) :
    4 ^ m ≤ (2 * m + 1) * Nat.choose (2 * m) m := by
  have hsum : ∑ j ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) j = 2 ^ (2 * m) :=
    Nat.sum_range_choose (2 * m)
  have h4 : 4 ^ m = 2 ^ (2 * m) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h4, ← hsum]
  calc
    ∑ j ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) j
        ≤ ∑ _j ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) m := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          simpa using Nat.choose_le_middle j (2 * m)
    _ = (2 * m + 1) * Nat.choose (2 * m) m := by simp

private lemma centralBinom_upper {m : ℕ} (hm : 1 ≤ m) :
    Nat.choose (2 * m) m ≤ (2 * m) ^ (primesUpTo (2 * m)).card := by
  set c := Nat.choose (2 * m) m
  have hc_pos : 0 < c := Nat.choose_pos (by omega)
  have hsub : c.primeFactors ⊆ primesUpTo (2 * m) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ c := Nat.dvd_of_mem_primeFactors hp
    have hp_dvd_fact : p ∣ (2 * m).factorial := by
      have hmul : c * m.factorial * m.factorial = (2 * m).factorial := by
        simpa [c, two_mul] using Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      exact dvd_trans hp_dvd ⟨m.factorial * m.factorial, by rw [← mul_assoc, hmul]⟩
    have hp_le : p ≤ 2 * m := (hp_prime.dvd_factorial).mp hp_dvd_fact
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_prime⟩
  calc
    c = ∏ p ∈ c.primeFactors, p ^ (c.factorization p) :=
      Nat.prod_primeFactors_pow_factorization hc_pos.ne'
    _ ≤ ∏ _p ∈ c.primeFactors, (2 * m) := by
      exact Finset.prod_le_prod (fun p _ => Nat.pow_factorization_choose_le (by omega : 0 < 2 * m))
    _ = (2 * m) ^ c.primeFactors.card := by simp
    _ ≤ (2 * m) ^ (primesUpTo (2 * m)).card :=
      Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)

private lemma two_mul_add_one_le_two_pow {m : ℕ} (hm : 4 ≤ m) : 2 * m + 1 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

private lemma chebyshev_primes_lower {m : ℕ} (hm : 16 ≤ m) :
    (m : ℝ) * Real.log 2 ≤ ((primesUpTo (2 * m)).card : ℝ) * Real.log (2 * m) := by
  have h1 : 4 ^ m ≤ (2 * m + 1) * (2 * m) ^ (primesUpTo (2 * m)).card :=
    (centralBinom_lower m).trans (Nat.mul_le_mul_left _ (centralBinom_upper (by omega)))
  have h2 : 2 * m + 1 ≤ 2 ^ m := two_mul_add_one_le_two_pow (by omega)
  have h3 : 2 ^ m * 2 ^ m ≤ 2 ^ m * (2 * m) ^ (primesUpTo (2 * m)).card := by
    calc
      2 ^ m * 2 ^ m = 4 ^ m := by rw [← mul_pow]; norm_num
      _ ≤ (2 * m + 1) * (2 * m) ^ (primesUpTo (2 * m)).card := h1
      _ ≤ 2 ^ m * (2 * m) ^ (primesUpTo (2 * m)).card := Nat.mul_le_mul_right _ h2
  have h4 : 2 ^ m ≤ (2 * m) ^ (primesUpTo (2 * m)).card :=
    Nat.le_of_mul_le_mul_left h3 (by positivity)
  have h4r : ((2 : ℝ) ^ m) ≤ ((2 * m : ℝ)) ^ (primesUpTo (2 * m)).card := by
    exact_mod_cast h4
  have hlog := Real.log_le_log (by positivity) h4r
  rw [Real.log_pow, Real.log_pow] at hlog
  exact hlog

private lemma exists_prime_pairs {k : ℕ} (hk : 20 ≤ k) :
    let B := 40 * k * (Nat.log 2 k + 2)
    ∃ (p q : Fin k ↪ ℕ),
      (∀ j, (p j).Prime ∧ p j ≤ B) ∧
      (∀ j, (q j).Prime ∧ k < q j ∧ q j ≤ B) := by
  intro B
  set m := 20 * k * (Nat.log 2 k + 2)
  have h2m : 2 * m = B := by ring
  have hlog2k_ge : 4 ≤ Nat.log 2 k := by
    have : 2 ^ 4 ≤ k := by omega
    exact Nat.le_log_of_pow_le (by norm_num) this
  have hm16 : 16 ≤ m := by
    have : 20 * 20 * 6 ≤ m := by dsimp [m]; nlinarith
    omega
  have hcheb := chebyshev_primes_lower hm16
  rw [show (2 * m : ℝ) = (B : ℝ) by exact_mod_cast h2m] at hcheb
  rw [h2m] at hcheb
  -- Upper bound log B ≤ 4 * log k
  have hlog2k_le : Nat.log 2 k ≤ k := Nat.log_le_self 2 k
  have hB_le : B ≤ k ^ 4 := by
    have h1 : B = 40 * k * (Nat.log 2 k + 2) := rfl
    have h2 : Nat.log 2 k + 2 ≤ 2 * k := by omega
    have h3 : B ≤ 80 * k ^ 2 := by nlinarith
    have h4 : 80 ≤ k ^ 2 := by nlinarith
    nlinarith
  have hlogB : Real.log (B : ℝ) ≤ 4 * Real.log (k : ℝ) := by
    have hBr : (B : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast hB_le
    have hBpos : (0 : ℝ) < (B : ℝ) := by
      have : 0 < B := by nlinarith
      exact_mod_cast this
    calc
      Real.log (B : ℝ) ≤ Real.log ((k : ℝ) ^ 4) := Real.log_le_log hBpos hBr
      _ = 4 * Real.log (k : ℝ) := by rw [Real.log_pow]; ring
  -- Lower bound m * log 2 ≥ 20 * k * log k
  have hpow : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by norm_num) k
  have hlogk_le : Real.log (k : ℝ) ≤ ((Nat.log 2 k + 1 : ℕ) : ℝ) * Real.log 2 := by
    have hkr : (k : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 k + 1) := by exact_mod_cast le_of_lt hpow
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    calc
      Real.log (k : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 k + 1)) := Real.log_le_log hkpos hkr
      _ = ((Nat.log 2 k + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
  have hm_lower : 20 * (k : ℝ) * Real.log (k : ℝ) ≤ (m : ℝ) * Real.log 2 := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hm_eq : (m : ℝ) = 20 * (k : ℝ) * ((Nat.log 2 k + 2 : ℕ) : ℝ) := by
      push_cast [m]; ring
    rw [hm_eq]
    have h1 : ((Nat.log 2 k + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 k + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_succ _
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h2 : Real.log (k : ℝ) ≤ ((Nat.log 2 k + 2 : ℕ) : ℝ) * Real.log 2 := by nlinarith
    nlinarith
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hcard_ge : 5 * k ≤ (primesUpTo B).card := by
    have hcard_r : (5 * k : ℝ) ≤ ((primesUpTo B).card : ℝ) := by
      have h1 : 20 * (k : ℝ) * Real.log (k : ℝ) ≤ ((primesUpTo B).card : ℝ) * (4 * Real.log (k : ℝ)) := by
        calc
          20 * (k : ℝ) * Real.log (k : ℝ) ≤ (m : ℝ) * Real.log 2 := hm_lower
          _ ≤ ((primesUpTo B).card : ℝ) * Real.log (B : ℝ) := hcheb
          _ ≤ ((primesUpTo B).card : ℝ) * (4 * Real.log (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogB (Nat.cast_nonneg _)
      nlinarith
    exact_mod_cast hcard_r
  -- Extract k primes in primesUpTo B and k primes in (primesUpTo B).filter (k < ·)
  have hk_le_P : k ≤ (primesUpTo B).card := by omega
  obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hk_le_P
  let Qset := (primesUpTo B).filter (fun r => k < r)
  have hQcard_ge : k ≤ Qset.card := by
    have hsmall : ((primesUpTo B).filter (fun r => ¬ k < r)).card ≤ k + 1 := by
      have hsub : (primesUpTo B).filter (fun r => ¬ k < r) ⊆ Finset.range (k + 1) := by
        intro r hr
        have := (Finset.mem_filter.mp hr).2
        exact Finset.mem_range.mpr (by omega)
      exact (Finset.card_le_card hsub).trans (by simp)
    have hadd : Qset.card + ((primesUpTo B).filter (fun r => ¬ k < r)).card = (primesUpTo B).card :=
      Finset.card_filter_add_card_filter_not _
    omega
  obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq hQcard_ge
  let eP : Fin k ≃ P := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hPcard])).symm
  let eQ : Fin k ≃ Q := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hQcard])).symm
  refine ⟨⟨fun j => (eP j).val, fun i j h => eP.injective (Subtype.ext h)⟩,
          ⟨fun j => (eQ j).val, fun i j h => eQ.injective (Subtype.ext h)⟩, ?_, ?_⟩
  · intro j
    have hmem := hPsub (eP j).property
    have hf := Finset.mem_filter.mp hmem
    exact ⟨hf.2, by change (eP j).val ≤ B; have := Finset.mem_range.mp hf.1; omega⟩
  · intro j
    have hmem := hQsub (eQ j).property
    have hf1 := Finset.mem_filter.mp hmem
    have hf2 := Finset.mem_filter.mp hf1.1
    exact ⟨hf2.2, hf1.2, by change (eQ j).val ≤ B; have := Finset.mem_range.mp hf2.1; omega⟩

private lemma crt_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (m a : ι → ℕ)
    (hm_pos : ∀ i ∈ s, 0 < m i)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j)) :
    ∃ n₀ < ∏ i ∈ s, m i, ∀ i ∈ s, n₀ ≡ a i [MOD m i] := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp, by simp⟩
  | @insert x s hx ih =>
    have hprod_pos : 0 < ∏ i ∈ s, m i :=
      Finset.prod_pos (fun i hi => hm_pos i (Finset.mem_insert_of_mem hi))
    have hx_pos : 0 < m x := hm_pos x (Finset.mem_insert_self x s)
    obtain ⟨n₁, hn₁_lt, hn₁_mod⟩ := ih
      (fun i hi => hm_pos i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
    have hcop_x : Nat.Coprime (m x) (∏ i ∈ s, m i) :=
      Nat.Coprime.prod_right (fun i hi => hcop x (Finset.mem_insert_self x s)
        i (Finset.mem_insert_of_mem hi) (fun h => hx (h ▸ hi)))
    let res := Nat.chineseRemainder hcop_x (a x) n₁
    refine ⟨res.val % (m x * ∏ i ∈ s, m i), ?_, ?_⟩
    · rw [Finset.prod_insert hx]
      exact Nat.mod_lt _ (Nat.mul_pos hx_pos hprod_pos)
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · have h1 : res.val % (m i * ∏ j ∈ s, m j) ≡ res.val [MOD m i] :=
          Nat.ModEq.of_dvd (dvd_mul_right _ _) (Nat.mod_modEq _ _)
        exact h1.trans res.property.1
      · have h1 : res.val % (m x * ∏ j ∈ s, m j) ≡ res.val [MOD ∏ j ∈ s, m j] :=
          Nat.ModEq.of_dvd (dvd_mul_left _ _) (Nat.mod_modEq _ _)
        have h2 : res.val % (m x * ∏ j ∈ s, m j) ≡ n₁ [MOD ∏ j ∈ s, m j] :=
          h1.trans res.property.2
        have h3 : res.val % (m x * ∏ j ∈ s, m j) ≡ n₁ [MOD m i] :=
          Nat.ModEq.of_dvd (Finset.dvd_prod_of_mem m his) h2
        exact h3.trans (hn₁_mod i his)

private lemma card_filter_dvd_ap {N M c d : ℕ} (hd : 0 < d) (hcop : Nat.Coprime M d) :
    ((Finset.range N).filter (fun t => d ∣ c + t * M)).card ≤ N / d + 1 := by
  let S := (Finset.range N).filter (fun t => d ∣ c + t * M)
  have hsub : S.image (fun t => t / d) ⊆ Finset.range (N / d + 1) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
    have htN : t < N := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    have : t / d ≤ N / d := Nat.div_le_div_right (le_of_lt htN)
    exact Finset.mem_range.mpr (by omega)
  have hinj : Set.InjOn (fun t => t / d) (S : Set ℕ) := by
    intro t₁ ht₁ t₂ ht₂ hdiv
    dsimp only at hdiv
    have hd₁ : d ∣ c + t₁ * M := (Finset.mem_filter.mp ht₁).2
    have hd₂ : d ∣ c + t₂ * M := (Finset.mem_filter.mp ht₂).2
    have hrem₁ : t₁ % d < d := Nat.mod_lt t₁ hd
    have hrem₂ : t₂ % d < d := Nat.mod_lt t₂ hd
    have heq₁ : d * (t₁ / d) + t₁ % d = t₁ := Nat.div_add_mod t₁ d
    have heq₂ : d * (t₂ / d) + t₂ % d = t₂ := Nat.div_add_mod t₂ d
    rw [hdiv] at heq₁
    by_cases hle : t₁ ≤ t₂
    · have hdsub : d ∣ (t₂ - t₁) * M := by
        have h1 : (c + t₂ * M) - (c + t₁ * M) = (t₂ - t₁) * M := by
          rw [Nat.sub_mul]; omega
        rw [← h1]
        exact Nat.dvd_sub hd₂ hd₁
      have hd_diff : d ∣ t₂ - t₁ := hcop.symm.dvd_of_dvd_mul_right hdsub
      have hlt : t₂ - t₁ < d := by omega
      have hzero : t₂ - t₁ = 0 := Nat.eq_zero_of_dvd_of_lt hd_diff hlt
      omega
    · have hle' : t₂ ≤ t₁ := by omega
      have hdsub : d ∣ (t₁ - t₂) * M := by
        have h1 : (c + t₁ * M) - (c + t₂ * M) = (t₁ - t₂) * M := by
          rw [Nat.sub_mul]; omega
        rw [← h1]
        exact Nat.dvd_sub hd₁ hd₂
      have hd_diff : d ∣ t₁ - t₂ := hcop.symm.dvd_of_dvd_mul_right hdsub
      have hlt : t₁ - t₂ < d := by omega
      have hzero : t₁ - t₂ = 0 := Nat.eq_zero_of_dvd_of_lt hd_diff hlt
      omega
  calc
    S.card = (S.image (fun t => t / d)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (N / d + 1)).card := Finset.card_le_card hsub
    _ = N / d + 1 := Finset.card_range _

private lemma sum_inv_sq_le_one (R : ℕ) :
    ∑ r ∈ Finset.Icc 2 R, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 := by
  induction R with
  | zero => simp
  | succ m ih =>
    by_cases hm : m < 1
    · have : m = 0 := by omega
      subst this; simp
    · have hm1 : 1 ≤ m := by omega
      have hsub : ∑ r ∈ Finset.Icc 2 (m + 1), (1 : ℝ) / (r : ℝ) ^ 2 ≤ 1 - 1 / (m + 1 : ℝ) := by
        clear ih hm
        induction m, hm1 using Nat.le_induction with
        | base =>
          norm_num [Finset.Icc_self]
        | succ k hk ih2 =>
          rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1 + 1)]
          have hstep : (1 : ℝ) / ((k + 1 + 1 : ℕ) : ℝ) ^ 2 ≤
              1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 1 + 1 : ℕ) : ℝ) := by
            have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have hk1pos : (0 : ℝ) < (k : ℝ) + 1 + 1 := by positivity
            push_cast
            rw [div_sub_div _ _ hkpos.ne' hk1pos.ne', one_mul, mul_one]
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
          push_cast at hstep ⊢
          linarith
      have hpos : (0 : ℝ) ≤ 1 / (m + 1 : ℝ) := by positivity
      linarith

private lemma four_mul_sq_lt_two_pow {k : ℕ} (hk : 20 ≤ k) :
    4 * k ^ 2 < 2 ^ (k - 2) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h1 : 2 ^ (m + 1 - 2) = 2 * 2 ^ (m - 2) := by
      have : m + 1 - 2 = (m - 2) + 1 := by omega
      rw [this, pow_succ']
    nlinarith

private lemma dvd_tau_of_exact_pow {m p q : ℕ} (hp : p.Prime) (hq : 2 ≤ q)
    (hm : 0 < m) (hdvd : p ^ (q - 1) ∣ m) (hndvd : ¬ p ^ q ∣ m) :
    q ∣ τ m := by
  have hfact : m.factorization p = q - 1 := by
    have hle : q - 1 ≤ m.factorization p := (hp.pow_dvd_iff_le_factorization hm.ne').mp hdvd
    have hlt : ¬ q ≤ m.factorization p := fun h =>
      hndvd ((hp.pow_dvd_iff_le_factorization hm.ne').mpr h)
    omega
  rw [τ, Nat.card_divisors hm.ne']
  have hmem : p ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_pow_self p (by omega)) hdvd, hm.ne'⟩
  have h1 : m.factorization p + 1 = q := by omega
  rw [← h1]
  exact Finset.dvd_prod_of_mem (fun r => m.factorization r + 1) hmem

private lemma prime_dvd_finset_prod {ι : Type*} [DecidableEq ι] {q : ℕ} (hq : q.Prime)
    (s : Finset ι) (f : ι → ℕ) (h : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  induction s using Finset.induction_on with
  | empty =>
    simp at h
    exact absurd h hq.ne_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hq.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, hi, hqi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem hi, hqi⟩

private lemma exists_prime_pow_of_prime_dvd_tau {m q : ℕ} (hq : q.Prime) (hm : 0 < m)
    (hdvd : q ∣ τ m) :
    ∃ r ∈ m.primeFactors, q ∣ (m.factorization r + 1) ∧ r ^ (q - 1) ∣ m := by
  rw [τ, Nat.card_divisors hm.ne'] at hdvd
  obtain ⟨r, hr, hqr⟩ := prime_dvd_finset_prod hq _ _ hdvd
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr_pos : 1 ≤ m.factorization r :=
    (hr_prime.dvd_iff_one_le_factorization hm.ne').mp (Nat.dvd_of_mem_primeFactors hr)
  have hle : q ≤ m.factorization r + 1 := Nat.le_of_dvd (by omega) hqr
  have hpow : r ^ (q - 1) ∣ m :=
    (hr_prime.pow_dvd_iff_le_factorization hm.ne').mpr (by omega)
  exact ⟨r, hr, hqr, hpow⟩

private lemma two_pow_gt_self (k : ℕ) : k < 2 ^ k := Nat.lt_two_pow_self

private lemma exists_distinct_tau_block {x k : ℕ} (hk : 20 ≤ k)
    (hM_bound : ∀ (p q : Fin k ↪ ℕ),
      (∀ j, (p j).Prime ∧ p j ≤ 40 * k * (Nat.log 2 k + 2)) →
      (∀ j, (q j).Prime ∧ k < q j ∧ q j ≤ 40 * k * (Nat.log 2 k + 2)) →
      (∏ j : Fin k, (p j) ^ (q j) : ℕ) ≤ Nat.sqrt x)
    (hx_k : 2 * k ≤ x)
    (hsqrt_large : 16 * k ^ 2 * (Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 19)) + 1) < Nat.sqrt x) :
    k ≤ F (x : ℝ) := by
  set B := 40 * k * (Nat.log 2 k + 2)
  obtain ⟨p, q, hp, hq⟩ := exists_prime_pairs hk
  let m : Fin k → ℕ := fun j => (p j) ^ (q j)
  let M : ℕ := ∏ j : Fin k, m j
  have hm_pos : ∀ j ∈ (Finset.univ : Finset (Fin k)), 0 < m j :=
    fun j _ => pow_pos (hp j).1.pos _
  have hcop : ∀ i ∈ (Finset.univ : Finset (Fin k)), ∀ j ∈ (Finset.univ : Finset (Fin k)),
      i ≠ j → Nat.Coprime (m i) (m j) := by
    intro i _ j _ hij
    have hne : p i ≠ p j := fun h => hij (p.injective h)
    exact ((Nat.coprime_primes (hp i).1 (hp j).1).mpr hne).pow _ _
  let a : Fin k → ℕ := fun j => (p j) ^ (q j - 1) - (j.val + 1)
  obtain ⟨n₀, hn₀_lt, hn₀_mod⟩ := crt_finset Finset.univ m a hm_pos hcop
  have hM_le_sqrt : M ≤ Nat.sqrt x := hM_bound p q hp hq
  have hM_pos : 0 < M := Finset.prod_pos (fun j _ => hm_pos j (Finset.mem_univ j))
  have hsqrt_pos : 4 ≤ Nat.sqrt x := by
    have : 16 * 20 ^ 2 * 1 < Nat.sqrt x := by
      have : 1 ≤ Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 19)) + 1 := by omega
      nlinarith
    omega
  -- Set N' = (x - k) / M - 1; for t < N', n₀ + t * M + k ≤ x
  set N' := (x - k) / M - 1
  have hN'_ge : Nat.sqrt x / 4 ≤ N' := by
    have hx_ge : (Nat.sqrt x) ^ 2 ≤ x := by rw [sq]; exact Nat.sqrt_le x
    have hxk : (Nat.sqrt x) ^ 2 / 2 ≤ x - k := by omega
    have hdiv : (Nat.sqrt x) / 2 ≤ (x - k) / M := by
      refine (Nat.le_div_iff_mul_le hM_pos).mpr ?_
      have h1 : (Nat.sqrt x / 2) * M ≤ (Nat.sqrt x / 2) * Nat.sqrt x :=
        Nat.mul_le_mul_left _ hM_le_sqrt
      have h2 : (Nat.sqrt x / 2) * Nat.sqrt x ≤ (Nat.sqrt x) ^ 2 / 2 := by
        rw [sq, Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
        have hdiv2 : Nat.sqrt x / 2 * 2 ≤ Nat.sqrt x := Nat.div_mul_le_self (Nat.sqrt x) 2
        calc
          Nat.sqrt x / 2 * Nat.sqrt x * 2 = (Nat.sqrt x / 2 * 2) * Nat.sqrt x := by ring
          _ ≤ Nat.sqrt x * Nat.sqrt x := Nat.mul_le_mul_right _ hdiv2
      omega
    omega
  have hN'_pos : 0 < N' := by omega
  -- Define Bad t
  let Rmax : ℕ := Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 19)) + 1
  let BadSet : Finset ℕ :=
    (Finset.univ : Finset (Fin k)).biUnion fun i =>
      (Finset.univ : Finset (Fin k)).biUnion fun j =>
        if i = j then ∅ else
        ((Finset.Icc 2 Rmax).filter (fun r => r.Prime ∧ ∀ idx : Fin k, r ≠ p idx)).biUnion fun r =>
          (Finset.range N').filter (fun t => r ^ (q j - 1) ∣ n₀ + t * M + (i.val + 1))
  have hBad_card_lt : BadSet.card < N' := by
    -- Cast to ℝ for clean summation
    have hBad_r : (BadSet.card : ℝ) < (N' : ℝ) := by
      have h1 : (BadSet.card : ℝ) ≤
          ∑ i : Fin k, ∑ j : Fin k,
            ∑ r ∈ (Finset.Icc 2 Rmax).filter (fun r => r.Prime ∧ ∀ idx : Fin k, r ≠ p idx),
              (((Finset.range N').filter (fun t => r ^ (q j - 1) ∣ n₀ + t * M + (i.val + 1))).card : ℝ) := by
        have hnat : BadSet.card ≤
            ∑ i : Fin k, ∑ j : Fin k,
              ∑ r ∈ (Finset.Icc 2 Rmax).filter (fun r => r.Prime ∧ ∀ idx : Fin k, r ≠ p idx),
                ((Finset.range N').filter (fun t => r ^ (q j - 1) ∣ n₀ + t * M + (i.val + 1))).card := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => ?_)
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => ?_)
          split_ifs
          · simp
          · exact Finset.card_biUnion_le
        exact_mod_cast hnat
      have hterm : ∀ (i j : Fin k) (r : ℕ),
          r ∈ (Finset.Icc 2 Rmax).filter (fun r => r.Prime ∧ ∀ idx : Fin k, r ≠ p idx) →
          (((Finset.range N').filter (fun t => r ^ (q j - 1) ∣ n₀ + t * M + (i.val + 1))).card : ℝ) ≤
            (N' : ℝ) / ((2 : ℝ) ^ (k - 2) * (r : ℝ) ^ 2) + 1 := by
        intro i j r hr
        have hr_mem := Finset.mem_filter.mp hr
        have hr_Icc := Finset.mem_Icc.mp hr_mem.1
        have hr_prime : r.Prime := hr_mem.2.1
        have hr_notp : ∀ idx : Fin k, r ≠ p idx := hr_mem.2.2
        have hcop_r : Nat.Coprime M (r ^ (q j - 1)) := by
          refine Nat.Coprime.pow_right _ ?_
          refine Nat.Coprime.prod_left (fun idx _ => ?_)
          exact Nat.Coprime.pow_left _ ((Nat.coprime_primes (hp idx).1 hr_prime).mpr (hr_notp idx).symm)
        have hd_pos : 0 < r ^ (q j - 1) := pow_pos hr_prime.pos _
        have hcap := card_filter_dvd_ap (N := N') (M := M) (c := n₀ + (i.val + 1))
          (d := r ^ (q j - 1)) hd_pos hcop_r
        have hrew : (Finset.range N').filter (fun t => r ^ (q j - 1) ∣ n₀ + t * M + (i.val + 1)) =
            (Finset.range N').filter (fun t => r ^ (q j - 1) ∣ n₀ + (i.val + 1) + t * M) := by
          congr 1; ext t; ring_nf
        rw [hrew]
        have hpow_ge : 2 ^ (k - 2) * r ^ 2 ≤ r ^ (q j - 1) := by
          have hqj : k ≤ q j - 1 := by have := (hq j).2.1; omega
          have hsplit : r ^ (q j - 1) = r ^ (q j - 1 - 2) * r ^ 2 := by
            rw [← pow_add]; congr 1; omega
          rw [hsplit]
          refine Nat.mul_le_mul_right _ ?_
          calc
            2 ^ (k - 2) ≤ 2 ^ (q j - 1 - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ ≤ r ^ (q j - 1 - 2) := Nat.pow_le_pow_left hr_Icc.1 _
        have hdiv_le : ((N' / r ^ (q j - 1) : ℕ) : ℝ) ≤ (N' : ℝ) / ((2 : ℝ) ^ (k - 2) * (r : ℝ) ^ 2) := by
          have h1 : ((N' / r ^ (q j - 1) : ℕ) : ℝ) ≤ (N' : ℝ) / ((r ^ (q j - 1) : ℕ) : ℝ) :=
            Nat.cast_div_le
          have h2 : (N' : ℝ) / ((r ^ (q j - 1) : ℕ) : ℝ) ≤ (N' : ℝ) / ((2 : ℝ) ^ (k - 2) * (r : ℝ) ^ 2) := by
            have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_prime.pos
            refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_
            exact_mod_cast hpow_ge
          exact h1.trans h2
        have hcap_r : (((Finset.range N').filter (fun t => r ^ (q j - 1) ∣ n₀ + (i.val + 1) + t * M)).card : ℝ) ≤
            ((N' / r ^ (q j - 1) : ℕ) : ℝ) + 1 := by
          exact_mod_cast hcap
        linarith
      have hinner : ∀ (i j : Fin k),
          ∑ r ∈ (Finset.Icc 2 Rmax).filter (fun r => r.Prime ∧ ∀ idx : Fin k, r ≠ p idx),
            (((Finset.range N').filter (fun t => r ^ (q j - 1) ∣ n₀ + t * M + (i.val + 1))).card : ℝ) ≤
          (N' : ℝ) / (2 : ℝ) ^ (k - 2) + (Rmax : ℝ) := by
        intro i j
        calc
          ∑ r ∈ (Finset.Icc 2 Rmax).filter (fun r => r.Prime ∧ ∀ idx : Fin k, r ≠ p idx),
              (((Finset.range N').filter (fun t => r ^ (q j - 1) ∣ n₀ + t * M + (i.val + 1))).card : ℝ)
              ≤ ∑ r ∈ (Finset.Icc 2 Rmax).filter (fun r => r.Prime ∧ ∀ idx : Fin k, r ≠ p idx),
                  ((N' : ℝ) / ((2 : ℝ) ^ (k - 2) * (r : ℝ) ^ 2) + 1) :=
                Finset.sum_le_sum (fun r hr => hterm i j r hr)
          _ ≤ ∑ r ∈ Finset.Icc 2 Rmax, ((N' : ℝ) / ((2 : ℝ) ^ (k - 2) * (r : ℝ) ^ 2) + 1) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
          _ = (N' : ℝ) / (2 : ℝ) ^ (k - 2) * (∑ r ∈ Finset.Icc 2 Rmax, (1 : ℝ) / (r : ℝ) ^ 2) +
                ((Finset.Icc 2 Rmax).card : ℝ) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl (fun r _ => by ring)
          _ ≤ (N' : ℝ) / (2 : ℝ) ^ (k - 2) * 1 + (Rmax : ℝ) := by
                have hinv := sum_inv_sq_le_one Rmax
                have hcard_Icc : ((Finset.Icc 2 Rmax).card : ℝ) ≤ (Rmax : ℝ) := by
                  have : (Finset.Icc 2 Rmax).card ≤ Rmax := by
                    rw [Nat.card_Icc]; omega
                  exact_mod_cast this
                have hnonneg : (0 : ℝ) ≤ (N' : ℝ) / (2 : ℝ) ^ (k - 2) := by positivity
                nlinarith
          _ = (N' : ℝ) / (2 : ℝ) ^ (k - 2) + (Rmax : ℝ) := by ring
      have htotal : (BadSet.card : ℝ) ≤ (k : ℝ) ^ 2 * ((N' : ℝ) / (2 : ℝ) ^ (k - 2) + (Rmax : ℝ)) := by
        calc
          (BadSet.card : ℝ) ≤ ∑ i : Fin k, ∑ j : Fin k, ((N' : ℝ) / (2 : ℝ) ^ (k - 2) + (Rmax : ℝ)) :=
            h1.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hinner i j)
          _ = (k : ℝ) ^ 2 * ((N' : ℝ) / (2 : ℝ) ^ (k - 2) + (Rmax : ℝ)) := by
            simp; ring
      have hpart1 : (k : ℝ) ^ 2 * ((N' : ℝ) / (2 : ℝ) ^ (k - 2)) < (N' : ℝ) / 4 := by
        have h4k : (4 : ℝ) * (k : ℝ) ^ 2 < (2 : ℝ) ^ (k - 2) := by
          exact_mod_cast four_mul_sq_lt_two_pow hk
        have hN'r : (0 : ℝ) < (N' : ℝ) := by exact_mod_cast hN'_pos
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k - 2) := by positivity
        rw [show (k : ℝ) ^ 2 * ((N' : ℝ) / (2 : ℝ) ^ (k - 2)) = (k : ℝ) ^ 2 * (N' : ℝ) / (2 : ℝ) ^ (k - 2) by ring]
        rw [div_lt_div_iff₀ h2pos (by norm_num : (0 : ℝ) < 4)]
        nlinarith
      have hpart2 : (k : ℝ) ^ 2 * (Rmax : ℝ) < (N' : ℝ) / 2 := by
        have hnat1 : 16 * (k ^ 2 * Rmax) < Nat.sqrt x := by
          dsimp [Rmax]; linarith
        have hpos_term : 1 ≤ k ^ 2 * Rmax := by
          have hk2 : 1 ≤ k ^ 2 := by nlinarith
          have hR : 1 ≤ Rmax := by dsimp [Rmax]; omega
          nlinarith
        have hnat : 2 * (k ^ 2 * Rmax) < N' := by omega
        have hr : (2 : ℝ) * ((k : ℝ) ^ 2 * (Rmax : ℝ)) < (N' : ℝ) := by exact_mod_cast hnat
        linarith
      linarith
    exact_mod_cast hBad_r
  -- Pick t ∈ range N' \ BadSet
  have hex_good : ((Finset.range N') \ BadSet).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : Finset.range N' ⊆ BadSet := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega
  obtain ⟨t, ht⟩ := hex_good
  have ht_lt : t < N' := Finset.mem_range.mp (Finset.mem_sdiff.mp ht).1
  have ht_notbad : t ∉ BadSet := (Finset.mem_sdiff.mp ht).2
  set n := n₀ + t * M
  have hnk_le_x : n + k ≤ x := by
    have h1 : n + k < (t + 1) * M + k := by
      have hn₀_lt' : n₀ < M := hn₀_lt
      have : n = n₀ + t * M := rfl
      nlinarith
    have h2 : (t + 1) * M ≤ (x - k) / M * M := by
      refine Nat.mul_le_mul_right M ?_
      omega
    have h3 : (x - k) / M * M ≤ x - k := Nat.div_mul_le_self (x - k) M
    omega
  -- Prove (Set.Ioc n (n + k)).InjOn τ
  refine le_F_of_injOn hnk_le_x ?_
  intro u hu v hv huv
  rcases hu with ⟨hu_gt, hu_le⟩
  rcases hv with ⟨hv_gt, hv_le⟩
  let i : Fin k := ⟨u - n - 1, by omega⟩
  let j : Fin k := ⟨v - n - 1, by omega⟩
  have hu_eq : u = n + (i.val + 1) := by dsimp [i]; omega
  have hv_eq : v = n + (j.val + 1) := by dsimp [j]; omega
  by_contra hne_uv
  have hij : i ≠ j := by
    intro heq
    apply hne_uv
    rw [hu_eq, hv_eq, heq]
  -- Show q j ∣ τ v
  have hmod_j : n + (j.val + 1) ≡ (p j) ^ (q j - 1) [MOD (p j) ^ (q j)] := by
    have h1 : n₀ ≡ a j [MOD m j] := hn₀_mod j (Finset.mem_univ j)
    have h2 : t * M ≡ 0 [MOD m j] := by
      rw [Nat.modEq_zero_iff_dvd]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem m (Finset.mem_univ j)) t
    have h3 : n₀ + t * M ≡ a j + 0 [MOD m j] := h1.add h2
    have h4 : n₀ + t * M + (j.val + 1) ≡ a j + (j.val + 1) [MOD m j] := by
      simpa using h3.add_right (j.val + 1)
    have ha_add : a j + (j.val + 1) = (p j) ^ (q j - 1) := by
      have h2le : 2 ≤ p j := (hp j).1.two_le
      have hkle : k ≤ q j - 1 := by have := (hq j).2.1; omega
      have hpow_gt : j.val + 1 ≤ (p j) ^ (q j - 1) := by
        calc
          j.val + 1 ≤ k := by omega
          _ ≤ 2 ^ k := le_of_lt (two_pow_gt_self k)
          _ ≤ 2 ^ (q j - 1) := Nat.pow_le_pow_right (by norm_num) hkle
          _ ≤ (p j) ^ (q j - 1) := Nat.pow_le_pow_left h2le _
      dsimp [a]; omega
    rwa [ha_add] at h4
  have hdv_j : (p j) ^ (q j - 1) ∣ v := by
    rw [hv_eq]
    have h1 : (p j) ^ (q j - 1) ∣ (p j) ^ (q j) := Nat.pow_dvd_pow (p j) (Nat.sub_le _ _)
    have h2 : n + (j.val + 1) ≡ (p j) ^ (q j - 1) [MOD (p j) ^ (q j - 1)] :=
      Nat.ModEq.of_dvd h1 hmod_j
    rw [← Nat.modEq_zero_iff_dvd]
    exact h2.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
  have hndv_j : ¬ (p j) ^ (q j) ∣ v := by
    rw [hv_eq, ← Nat.modEq_zero_iff_dvd]
    intro h0
    have h1 : (p j) ^ (q j - 1) ≡ 0 [MOD (p j) ^ (q j)] := hmod_j.symm.trans h0
    rw [Nat.modEq_zero_iff_dvd] at h1
    have hlt : (p j) ^ (q j - 1) < (p j) ^ (q j) :=
      Nat.pow_lt_pow_right (hp j).1.one_lt (by have := (hq j).2.1; omega)
    have hpos : 0 < (p j) ^ (q j - 1) := pow_pos (hp j).1.pos _
    exact absurd (Nat.le_of_dvd hpos h1) (not_le_of_gt hlt)
  have hqj_dvd_tau_v : q j ∣ τ v :=
    dvd_tau_of_exact_pow (hp j).1 (by have := (hq j).2.1; omega) (by omega) hdv_j hndv_j
  rw [← huv] at hqj_dvd_tau_v
  -- Now extract prime r dividing u with q j ∣ (u.factorization r + 1) and r ^ (q j - 1) ∣ u
  obtain ⟨r, hr_mem, hqr_dvd, hr_pow_dvd⟩ :=
    exists_prime_pow_of_prime_dvd_tau (hq j).1 (by omega) hqj_dvd_tau_v
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
  by_cases hr_in_p : ∃ idx : Fin k, r = p idx
  · obtain ⟨idx, rfl⟩ := hr_in_p
    by_cases hidx : idx = i
    · subst hidx
      -- Then u.factorization (p i) = q i - 1, so q j ∣ q i, impossible
      have hmod_i : n + (i.val + 1) ≡ (p i) ^ (q i - 1) [MOD (p i) ^ (q i)] := by
        have h1 : n₀ ≡ a i [MOD m i] := hn₀_mod i (Finset.mem_univ i)
        have h2 : t * M ≡ 0 [MOD m i] := by
          rw [Nat.modEq_zero_iff_dvd]
          exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) t
        have h3 : n₀ + t * M ≡ a i + 0 [MOD m i] := h1.add h2
        have h4 : n₀ + t * M + (i.val + 1) ≡ a i + (i.val + 1) [MOD m i] := by
          simpa using h3.add_right (i.val + 1)
        have ha_add : a i + (i.val + 1) = (p i) ^ (q i - 1) := by
          have h2le : 2 ≤ p i := (hp i).1.two_le
          have hkle : k ≤ q i - 1 := by have := (hq i).2.1; omega
          have hpow_gt : i.val + 1 ≤ (p i) ^ (q i - 1) := by
            calc
              i.val + 1 ≤ k := by omega
              _ ≤ 2 ^ k := le_of_lt (two_pow_gt_self k)
              _ ≤ 2 ^ (q i - 1) := Nat.pow_le_pow_right (by norm_num) hkle
              _ ≤ (p i) ^ (q i - 1) := Nat.pow_le_pow_left h2le _
          dsimp [a]; omega
        rwa [ha_add] at h4
      have hdv_i : (p i) ^ (q i - 1) ∣ u := by
        rw [hu_eq]
        have h1 : (p i) ^ (q i - 1) ∣ (p i) ^ (q i) := Nat.pow_dvd_pow (p i) (Nat.sub_le _ _)
        have h2 : n + (i.val + 1) ≡ (p i) ^ (q i - 1) [MOD (p i) ^ (q i - 1)] :=
          Nat.ModEq.of_dvd h1 hmod_i
        rw [← Nat.modEq_zero_iff_dvd]
        exact h2.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
      have hndv_i : ¬ (p i) ^ (q i) ∣ u := by
        rw [hu_eq, ← Nat.modEq_zero_iff_dvd]
        intro h0
        have h1 : (p i) ^ (q i - 1) ≡ 0 [MOD (p i) ^ (q i)] := hmod_i.symm.trans h0
        rw [Nat.modEq_zero_iff_dvd] at h1
        have hlt : (p i) ^ (q i - 1) < (p i) ^ (q i) :=
          Nat.pow_lt_pow_right (hp i).1.one_lt (by have := (hq i).2.1; omega)
        have hpos : 0 < (p i) ^ (q i - 1) := pow_pos (hp i).1.pos _
        exact absurd (Nat.le_of_dvd hpos h1) (not_le_of_gt hlt)
      have hfact_i : u.factorization (p i) = q i - 1 := by
        have hle : q i - 1 ≤ u.factorization (p i) :=
          ((hp i).1.pow_dvd_iff_le_factorization (by omega)).mp hdv_i
        have hlt : ¬ q i ≤ u.factorization (p i) := fun h =>
          hndv_i (((hp i).1.pow_dvd_iff_le_factorization (by omega)).mpr h)
        omega
      rw [hfact_i, show q i - 1 + 1 = q i by have := (hq i).2.1; omega] at hqr_dvd
      have hqeq : q j = q i := ((Nat.prime_dvd_prime_iff_eq (hq j).1 (hq i).1).mp hqr_dvd)
      exact hij (q.injective hqeq).symm
    · -- idx ≠ i: (p idx) ^ k divides both n + (idx.val + 1) and u = n + (i.val + 1), so divides |idx - i| < k
      have hmod_idx : n + (idx.val + 1) ≡ (p idx) ^ (q idx - 1) [MOD (p idx) ^ (q idx)] := by
        have h1 : n₀ ≡ a idx [MOD m idx] := hn₀_mod idx (Finset.mem_univ idx)
        have h2 : t * M ≡ 0 [MOD m idx] := by
          rw [Nat.modEq_zero_iff_dvd]
          exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem m (Finset.mem_univ idx)) t
        have h3 : n₀ + t * M ≡ a idx + 0 [MOD m idx] := h1.add h2
        have h4 : n₀ + t * M + (idx.val + 1) ≡ a idx + (idx.val + 1) [MOD m idx] := by
          simpa using h3.add_right (idx.val + 1)
        have ha_add : a idx + (idx.val + 1) = (p idx) ^ (q idx - 1) := by
          have h2le : 2 ≤ p idx := (hp idx).1.two_le
          have hkle : k ≤ q idx - 1 := by have := (hq idx).2.1; omega
          have hpow_gt : idx.val + 1 ≤ (p idx) ^ (q idx - 1) := by
            calc
              idx.val + 1 ≤ k := by omega
              _ ≤ 2 ^ k := le_of_lt (two_pow_gt_self k)
              _ ≤ 2 ^ (q idx - 1) := Nat.pow_le_pow_right (by norm_num) hkle
              _ ≤ (p idx) ^ (q idx - 1) := Nat.pow_le_pow_left h2le _
          dsimp [a]; omega
        rwa [ha_add] at h4
      have hdv_idx : (p idx) ^ k ∣ n + (idx.val + 1) := by
        have h1 : (p idx) ^ k ∣ (p idx) ^ (q idx - 1) :=
          Nat.pow_dvd_pow (p idx) (by have := (hq idx).2.1; omega)
        have h2 : (p idx) ^ (q idx - 1) ∣ (p idx) ^ (q idx) := Nat.pow_dvd_pow (p idx) (Nat.sub_le _ _)
        have h3 : n + (idx.val + 1) ≡ (p idx) ^ (q idx - 1) [MOD (p idx) ^ k] :=
          Nat.ModEq.of_dvd (dvd_trans h1 h2) hmod_idx
        rw [← Nat.modEq_zero_iff_dvd]
        exact h3.trans (Nat.modEq_zero_iff_dvd.mpr h1)
      have hdv_u : (p idx) ^ k ∣ n + (i.val + 1) := by
        rw [← hu_eq]
        exact dvd_trans (Nat.pow_dvd_pow (p idx) (by have := (hq j).2.1; omega)) hr_pow_dvd
      have hpow_gt_k : k < (p idx) ^ k :=
        lt_of_lt_of_le (two_pow_gt_self k) (Nat.pow_le_pow_left (hp idx).1.two_le k)
      by_cases hlt_idx : idx.val < i.val
      · have hdiff : (p idx) ^ k ∣ i.val - idx.val := by
          have : (n + (i.val + 1)) - (n + (idx.val + 1)) = i.val - idx.val := by omega
          rw [← this]
          exact Nat.dvd_sub hdv_u hdv_idx
        have hle := Nat.le_of_dvd (by omega) hdiff
        omega
      · have hgt_idx : i.val < idx.val := by
          have : idx.val ≠ i.val := fun h => hidx (Fin.ext h)
          omega
        have hdiff : (p idx) ^ k ∣ idx.val - i.val := by
          have : (n + (idx.val + 1)) - (n + (i.val + 1)) = idx.val - i.val := by omega
          rw [← this]
          exact Nat.dvd_sub hdv_idx hdv_u
        have hle := Nat.le_of_dvd (by omega) hdiff
        omega
  · -- r ∉ range p: show t ∈ BadSet, contradiction!
    push Not at hr_in_p
    have hr_le_Rmax : r ≤ Rmax := by
      have hr19 : r ^ 19 ≤ x := by
        have h1 : r ^ 19 ≤ r ^ (q j - 1) := Nat.pow_le_pow_right hr_prime.pos (by have := (hq j).2.1; omega)
        have h2 : r ^ (q j - 1) ≤ u := Nat.le_of_dvd (by omega) hr_pow_dvd
        omega
      have hr19_r : (r : ℝ) ^ (19 : ℝ) ≤ (x : ℝ) := by
        rw [show (19 : ℝ) = ((19 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact_mod_cast hr19
      have hr_r : (r : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 19) := by
        calc
          (r : ℝ) = ((r : ℝ) ^ (19 : ℝ)) ^ ((1 : ℝ) / 19) := by
            rw [← Real.rpow_mul (Nat.cast_nonneg r)]
            norm_num
          _ ≤ (x : ℝ) ^ ((1 : ℝ) / 19) :=
            Real.rpow_le_rpow (by positivity) hr19_r (by norm_num)
      have hfloor : r ≤ Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 19)) := Nat.le_floor hr_r
      omega
    have ht_in : t ∈ BadSet := by
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, ?_⟩
      simp only [hij, ↓reduceIte]
      refine Finset.mem_biUnion.mpr ⟨r, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_prime.two_le, hr_le_Rmax⟩, hr_prime, hr_in_p⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_lt, ?_⟩
        rwa [← hu_eq]
    exact ht_notbad ht_in

end Proof

theorem erdos_945.variants.lower_bound :
    (fun (x : ℕ) => (log x).sqrt /(log x).log) =O[atTop] fun (n : ℕ) => (F n : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨100, ?_⟩
  -- Establish all eventual asymptotic inequalities on x : ℕ
  have hlog_inf : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_inf : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_inf
  have hratio_inf : Tendsto (fun x : ℕ => Real.sqrt (Real.log (x : ℝ)) / Real.log (Real.log (x : ℝ))) atTop atTop := by
    have h1 : Tendsto (fun y : ℝ => Real.sqrt y / Real.log y) atTop atTop := by
      -- Use log y / y^(1/2) → 0
      have h3 : Tendsto (fun y : ℝ => Real.log y / y ^ (1 / 2 : ℝ)) atTop (nhds 0) := by
        simpa using (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
      have h4 : Tendsto (fun y : ℝ => (Real.log y / y ^ (1 / 2 : ℝ))⁻¹) atTop atTop := by
        refine Tendsto.inv_tendsto_nhdsGT_zero ?_
        rw [tendsto_nhdsWithin_iff]
        refine ⟨h3, ?_⟩
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with y hy
        exact div_pos (Real.log_pos hy) (Real.rpow_pos_of_pos (by linarith) _)
      refine h4.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      rw [inv_div, Real.sqrt_eq_rpow]
    exact h1.comp hlog_inf
  -- log x ≤ x^(1/19) eventually
  have hlog_le_rpow : ∀ᶠ x : ℕ in atTop, Real.log (x : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 19) := by
    have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 19 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_gt_atTop 1] with x hx hx1
    have h1 : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
    have h2 : 0 ≤ (x : ℝ) ^ ((1 : ℝ) / 19) := by positivity
    rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2, one_mul] at hx
    exact hx
  -- 32 * (x : ℝ) ^ (3 / 19) < (x : ℝ) ^ (1 / 2) / 2 eventually
  have hrpow_gap : ∀ᶠ x : ℕ in atTop,
      32 * (x : ℝ) ^ ((3 : ℝ) / 19) + 1 < Real.sqrt (x : ℝ) / 2 := by
    have h : Tendsto (fun x : ℕ => (x : ℝ) ^ ((13 : ℝ) / 38)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (13 : ℝ) / 38)).comp tendsto_natCast_atTop_atTop
    filter_upwards [h.eventually_gt_atTop (66 : ℝ), eventually_ge_atTop 1] with x hx hx1
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hge1 : (1 : ℝ) ≤ (x : ℝ) ^ ((3 : ℝ) / 19) :=
      Real.one_le_rpow (by exact_mod_cast hx1) (by norm_num)
    have hmul : 66 * (x : ℝ) ^ ((3 : ℝ) / 19) < (x : ℝ) ^ ((1 : ℝ) / 2) := by
      have hsum : (x : ℝ) ^ ((13 : ℝ) / 38) * (x : ℝ) ^ ((3 : ℝ) / 19) = (x : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hxpos]
        norm_num
      rw [← hsum]
      exact mul_lt_mul_of_pos_right hx (by positivity)
    rw [Real.sqrt_eq_rpow]
    linarith
  filter_upwards [
    hlog_inf.eventually_ge_atTop (10000 : ℝ),
    hloglog_inf.eventually_ge_atTop (5 : ℝ),
    hratio_inf.eventually_ge_atTop (2000 : ℝ),
    hlog_le_rpow,
    hrpow_gap,
    eventually_ge_atTop 1000
  ] with x hlog_ge hloglog_ge hratio_ge hlog_rpow hgap hx1000
  set L := Real.log (x : ℝ)
  set LL := Real.log L
  set k := Nat.floor (Real.sqrt L / (50 * LL))
  have hL_pos : 0 < L := by linarith
  have hLL_pos : 0 < LL := by linarith
  have hratio_ge' : 40 ≤ Real.sqrt L / (50 * LL) := by
    have : 2000 ≤ Real.sqrt L / LL := hratio_ge
    rw [mul_comm 50 LL, div_mul_eq_div_div]
    linarith
  have hk_ge : 20 ≤ k := by
    have : 40 ≤ k := Nat.le_floor hratio_ge'
    omega
  have hk_le_real : (k : ℝ) ≤ Real.sqrt L / (50 * LL) :=
    Nat.floor_le (by positivity)
  have hk_ge_real : Real.sqrt L / (100 * LL) ≤ (k : ℝ) := by
    have hlt : Real.sqrt L / (50 * LL) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
    have h1 : Real.sqrt L / (100 * LL) ≤ Real.sqrt L / (50 * LL) - 1 := by
      have : (2 : ℝ) ≤ Real.sqrt L / (50 * LL) := by linarith
      have hhalf : Real.sqrt L / (100 * LL) = (Real.sqrt L / (50 * LL)) / 2 := by ring
      linarith
    linarith
  -- Show k ≤ F x via exists_distinct_tau_block
  have hk_le_F : k ≤ F (x : ℝ) := by
    refine exists_distinct_tau_block hk_ge ?_ ?_ ?_
    · intro p q hp hq
      set B := 40 * k * (Nat.log 2 k + 2)
      set M := ∏ j : Fin k, (p j) ^ (q j)
      -- Bound log M ≤ (1/2) * L - 1, hence M ≤ Nat.sqrt x
      have hM_pos : 0 < M := Finset.prod_pos (fun j _ => pow_pos (hp j).1.pos _)
      have hB_pos : 0 < B := by positivity
      have hlogM : Real.log (M : ℝ) ≤ (k : ℝ) * (B : ℝ) * Real.log (B : ℝ) := by
        have hM_cast : (M : ℝ) = ∏ j : Fin k, ((p j : ℝ) ^ (q j)) := by
          dsimp [M]; push_cast; rfl
        rw [hM_cast, Real.log_prod (fun j _ => by exact_mod_cast (pow_pos (hp j).1.pos _).ne')]
        calc
          ∑ j : Fin k, Real.log ((p j : ℝ) ^ (q j))
              = ∑ j : Fin k, (q j : ℝ) * Real.log (p j : ℝ) := by
                refine Finset.sum_congr rfl (fun j _ => Real.log_pow _ _)
          _ ≤ ∑ _j : Fin k, (B : ℝ) * Real.log (B : ℝ) := by
                refine Finset.sum_le_sum (fun j _ => ?_)
                have hqj : (q j : ℝ) ≤ (B : ℝ) := by exact_mod_cast (hq j).2.2
                have hpj : Real.log (p j : ℝ) ≤ Real.log (B : ℝ) :=
                  Real.log_le_log (by exact_mod_cast (hp j).1.pos) (by exact_mod_cast (hp j).2)
                have hlogp_nn : 0 ≤ Real.log (p j : ℝ) :=
                  Real.log_nonneg (by exact_mod_cast (hp j).1.one_lt.le)
                exact mul_le_mul hqj hpj hlogp_nn (Nat.cast_nonneg B)
          _ = (k : ℝ) * ((B : ℝ) * Real.log (B : ℝ)) := by simp
          _ = (k : ℝ) * (B : ℝ) * Real.log (B : ℝ) := by ring
      -- Bound B ≤ 120 * k * log k and log B ≤ 4 * log k
      have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have hlog2k_r : (Nat.log 2 k : ℝ) ≤ 2 * Real.log (k : ℝ) := by
        have hpow : 2 ^ (Nat.log 2 k) ≤ k := Nat.pow_log_le_self 2 (by omega)
        have hpow_r : (2 : ℝ) ^ (Nat.log 2 k) ≤ (k : ℝ) := by exact_mod_cast hpow
        have hlog := Real.log_le_log (by positivity) hpow_r
        rw [Real.log_pow] at hlog
        nlinarith
      have hlogk_ge1 : (2 : ℝ) ≤ Real.log (k : ℝ) := by
        have : (Real.exp 2 : ℝ) ≤ (k : ℝ) := by
          have hexp2 : Real.exp 2 < 8 := by
            have := Real.exp_one_lt_d9
            calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
              _ < 2.7182818286 * 2.7182818286 := mul_lt_mul this (le_of_lt this) (Real.exp_pos 1) (by norm_num)
              _ < 8 := by norm_num
          have : (20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
          linarith
        calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
          _ ≤ Real.log (k : ℝ) := Real.log_le_log (Real.exp_pos 2) this
      have hB_le_r : (B : ℝ) ≤ 120 * (k : ℝ) * Real.log (k : ℝ) := by
        have hB_cast : (B : ℝ) = 40 * (k : ℝ) * ((Nat.log 2 k : ℝ) + 2) := by
          dsimp [B]; push_cast; ring
        rw [hB_cast]
        nlinarith
      have hlogB_le : Real.log (B : ℝ) ≤ 4 * Real.log (k : ℝ) := by
        have hB_le : B ≤ k ^ 4 := by
          have h2 : Nat.log 2 k + 2 ≤ 2 * k := by
            have := Nat.log_le_self 2 k; omega
          have h3 : B ≤ 80 * k ^ 2 := by dsimp [B]; nlinarith
          have h4 : 80 ≤ k ^ 2 := by nlinarith
          nlinarith
        have hBr : (B : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast hB_le
        calc
          Real.log (B : ℝ) ≤ Real.log ((k : ℝ) ^ 4) := Real.log_le_log (by exact_mod_cast hB_pos) hBr
          _ = 4 * Real.log (k : ℝ) := by rw [Real.log_pow]; ring
      have hlogk_le_LL : Real.log (k : ℝ) ≤ LL := by
        have hk_le_L : (k : ℝ) ≤ L := by
          have h1 : Real.sqrt L ≤ L := by
            have : 1 ≤ L := by linarith
            calc Real.sqrt L ≤ Real.sqrt (L * L) := Real.sqrt_le_sqrt (by nlinarith)
              _ = L := Real.sqrt_mul_self (by linarith)
          have h2 : 1 ≤ 50 * LL := by linarith
          have h3 : Real.sqrt L / (50 * LL) ≤ Real.sqrt L := div_le_self (Real.sqrt_nonneg _) h2
          linarith
        exact Real.log_le_log (by positivity) hk_le_L
      have hlogM_le : Real.log (M : ℝ) ≤ L / 2 - 1 := by
        have h1 : Real.log (M : ℝ) ≤ 480 * (k : ℝ) ^ 2 * (Real.log (k : ℝ)) ^ 2 := by
          have hBnn : 0 ≤ (B : ℝ) := Nat.cast_nonneg B
          have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg (by exact_mod_cast hB_pos)
          have hmul : (B : ℝ) * Real.log (B : ℝ) ≤ (120 * (k : ℝ) * Real.log (k : ℝ)) * (4 * Real.log (k : ℝ)) :=
            mul_le_mul hB_le_r hlogB_le hlogB_nn (by positivity)
          have hmul2 : (k : ℝ) * ((B : ℝ) * Real.log (B : ℝ)) ≤
              (k : ℝ) * ((120 * (k : ℝ) * Real.log (k : ℝ)) * (4 * Real.log (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg k)
          linarith
        have h2 : (k : ℝ) ^ 2 * (Real.log (k : ℝ)) ^ 2 ≤ L / 2500 := by
          have hk_sq : (k : ℝ) ^ 2 ≤ L / (2500 * LL ^ 2) := by
            have := pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le_real 2
            rw [div_pow, Real.sq_sqrt (le_of_lt hL_pos)] at this
            calc (k : ℝ) ^ 2 ≤ L / (50 * LL) ^ 2 := this
              _ = L / (2500 * LL ^ 2) := by ring
          have hlog_sq : (Real.log (k : ℝ)) ^ 2 ≤ LL ^ 2 :=
            pow_le_pow_left₀ (by linarith) hlogk_le_LL 2
          calc
            (k : ℝ) ^ 2 * (Real.log (k : ℝ)) ^ 2
                ≤ (L / (2500 * LL ^ 2)) * LL ^ 2 :=
                  mul_le_mul hk_sq hlog_sq (sq_nonneg _) (by positivity)
            _ = L / 2500 := by field_simp
        linarith
      -- From log M ≤ L / 2 - 1, deduce M ≤ Nat.sqrt x
      have hM_sq_le : M * M ≤ x := by
        have hlog_sq : Real.log ((M * M : ℕ) : ℝ) ≤ L := by
          push_cast
          rw [Real.log_mul (by exact_mod_cast hM_pos.ne') (by exact_mod_cast hM_pos.ne')]
          linarith
        have h1 : ((M * M : ℕ) : ℝ) ≤ (x : ℝ) := by
          have := Real.exp_le_exp.mpr hlog_sq
          rw [Real.exp_log (by exact_mod_cast Nat.mul_pos hM_pos hM_pos),
              Real.exp_log (by exact_mod_cast (by omega : 0 < x))] at this
          exact this
        exact_mod_cast h1
      exact Nat.le_sqrt.mpr hM_sq_le
    · -- 2 * k ≤ x
      have hk_le_L : (k : ℝ) ≤ L := by
        have h1 : Real.sqrt L ≤ L := by
          calc Real.sqrt L ≤ Real.sqrt (L * L) := Real.sqrt_le_sqrt (by nlinarith)
            _ = L := Real.sqrt_mul_self (by linarith)
        have h3 : Real.sqrt L / (50 * LL) ≤ Real.sqrt L := div_le_self (Real.sqrt_nonneg _) (by linarith)
        linarith
      have hL_le_x : 2 * L ≤ (x : ℝ) := by
        have h1 : L ≤ (x : ℝ) ^ ((1 : ℝ) / 19) := hlog_rpow
        have h2 : (x : ℝ) ^ ((1 : ℝ) / 19) ≤ (x : ℝ) / 2 := by
          have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
          have hpow1 : (x : ℝ) ^ ((1 : ℝ) / 19) ≤ (x : ℝ) ^ ((3 : ℝ) / 19) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)
          have hsqrt_le : Real.sqrt (x : ℝ) ≤ (x : ℝ) := by
            have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (by omega : 1 ≤ x)
            calc Real.sqrt (x : ℝ) ≤ Real.sqrt ((x : ℝ) * (x : ℝ)) := Real.sqrt_le_sqrt (by nlinarith)
              _ = (x : ℝ) := Real.sqrt_mul_self (by positivity)
          linarith
        linarith
      have : (2 * k : ℝ) ≤ (x : ℝ) := by linarith
      exact_mod_cast this
    · -- 16 * k^2 * (floor (x^(1/19)) + 1) < Nat.sqrt x
      have hk_le_rpow : (k : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 19) := by
        have h1 : Real.sqrt L ≤ L := by
          calc Real.sqrt L ≤ Real.sqrt (L * L) := Real.sqrt_le_sqrt (by nlinarith)
            _ = L := Real.sqrt_mul_self (by linarith)
        have h3 : Real.sqrt L / (50 * LL) ≤ Real.sqrt L := div_le_self (Real.sqrt_nonneg _) (by linarith)
        linarith
      have hfl_le : ((Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 19)) + 1 : ℕ) : ℝ) ≤
          2 * (x : ℝ) ^ ((1 : ℝ) / 19) := by
        have h1 : (Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 19)) : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 19) :=
          Nat.floor_le (by positivity)
        have h2 : (1 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 19) :=
          Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)
        push_cast; linarith
      have hlhs : ((16 * k ^ 2 * (Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 19)) + 1) : ℕ) : ℝ) ≤
          32 * (x : ℝ) ^ ((3 : ℝ) / 19) := by
        have hksq : (k : ℝ) ^ 2 ≤ ((x : ℝ) ^ ((1 : ℝ) / 19)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le_rpow 2
        have h3 : ((x : ℝ) ^ ((1 : ℝ) / 19)) ^ 2 * (x : ℝ) ^ ((1 : ℝ) / 19) =
            (x : ℝ) ^ ((3 : ℝ) / 19) := by
          rw [sq, ← Real.rpow_add (by exact_mod_cast (by omega : 0 < x)),
              ← Real.rpow_add (by exact_mod_cast (by omega : 0 < x))]
          norm_num
        push_cast
        calc
          16 * (k : ℝ) ^ 2 * ((Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 19)) : ℝ) + 1)
              ≤ 16 * ((x : ℝ) ^ ((1 : ℝ) / 19)) ^ 2 * (2 * (x : ℝ) ^ ((1 : ℝ) / 19)) := by
                have hfl_le' : (Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 19)) : ℝ) + 1 ≤
                    2 * (x : ℝ) ^ ((1 : ℝ) / 19) := by exact_mod_cast hfl_le
                exact mul_le_mul (by linarith) hfl_le' (by positivity) (by positivity)
          _ = 32 * (((x : ℝ) ^ ((1 : ℝ) / 19)) ^ 2 * (x : ℝ) ^ ((1 : ℝ) / 19)) := by ring
          _ = 32 * (x : ℝ) ^ ((3 : ℝ) / 19) := by rw [h3]
      have hsqrt_gt : Real.sqrt (x : ℝ) / 2 - 1 < (Nat.sqrt x : ℝ) := by
        have hlt : x < (Nat.sqrt x + 1) ^ 2 := Nat.lt_succ_sqrt' x
        have hlt_r : (x : ℝ) < ((Nat.sqrt x : ℝ) + 1) ^ 2 := by exact_mod_cast hlt
        have h1 : Real.sqrt (x : ℝ) < (Nat.sqrt x : ℝ) + 1 := by
          calc Real.sqrt (x : ℝ) < Real.sqrt (((Nat.sqrt x : ℝ) + 1) ^ 2) := Real.sqrt_lt_sqrt (by positivity) hlt_r
            _ = (Nat.sqrt x : ℝ) + 1 := Real.sqrt_sq (by positivity)
        have h2 : (0 : ℝ) ≤ Real.sqrt (x : ℝ) := Real.sqrt_nonneg _
        linarith
      have hstrict : ((16 * k ^ 2 * (Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 19)) + 1) : ℕ) : ℝ) < (Nat.sqrt x : ℝ) := by
        linarith
      exact_mod_cast hstrict
  -- Finish Big-O bound: ‖sqrt L / LL‖ ≤ 100 * ‖F x‖
  rw [Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) (le_of_lt hLL_pos)),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hFk : (k : ℝ) ≤ (F (x : ℝ) : ℝ) := by exact_mod_cast hk_le_F
  have hgoal : Real.sqrt L / LL ≤ 100 * (k : ℝ) := by
    have : Real.sqrt L / (100 * LL) * 100 = Real.sqrt L / LL := by field_simp
    linarith
  linarith

end Erdos945
