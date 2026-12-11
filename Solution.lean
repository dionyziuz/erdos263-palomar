module

public import Mathlib

public section

/-!
# Self-Contained Solution for Erdős Problem #263 Partial Results

Proves all thirteen public theorems in `Challenge.lean` (five core irrationality criteria and eight
explicit specializations) under `namespace Erdos263` with zero `sorry`, zero `native_decide`, zero
warnings, and only Lean's three standard axioms (`[propext, Quot.sound, Classical.choice]`). All
internal proof machinery is marked `private`. This file is also shipped byte-identically as the
ancillary manuscript artifact `paper/anc/Erdos263Core.lean`.
-/

namespace Erdos263

private lemma c2_summable_inv (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1)) :
    Summable (fun n => (1 : ℝ) / (b n : ℝ)) := by
  have hev : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) < (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) :=
    hlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_geometric_two).mul_left (2 : ℝ))
  have h1 : (1 / 2 : ℝ) < (b (k + N) : ℝ) / (2 : ℝ) ^ (2 ^ (k + N)) := hN (k + N) (Nat.le_add_left N k)
  have h2 : (1 / 2 : ℝ) * (2 : ℝ) ^ (2 ^ (k + N)) ≤ (b (k + N) : ℝ) := by
    have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (k + N)) := by positivity
    rw [lt_div_iff₀ hpow] at h1
    linarith
  have hk_le : k ≤ 2 ^ (k + N) := by
    calc k ≤ 2 ^ k := le_of_lt (Nat.lt_two_pow_self)
      _ ≤ 2 ^ (k + N) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right k N)
  have hpow_le : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 ^ (k + N)) :=
    pow_le_pow_right₀ (by norm_num) hk_le
  have hb_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ k ≤ (b (k + N) : ℝ) := by linarith
  have hbn_pos : (0 : ℝ) < (b (k + N) : ℝ) := Nat.cast_pos.mpr (hpos (k + N))
  rw [div_le_iff₀ hbn_pos]
  have hgeo : (2 : ℝ) * ((1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) * (2 : ℝ) ^ k) = 1 := by
    rw [one_div, inv_pow]
    field_simp
  have hmul : (2 : ℝ) * ((1 / 2 : ℝ) ^ k) * ((1 / 2 : ℝ) * (2 : ℝ) ^ k) ≤
      (2 : ℝ) * ((1 / 2 : ℝ) ^ k) * (b (k + N) : ℝ) :=
    mul_le_mul_of_nonneg_left hb_ge (by positivity)
  linarith

private lemma c2_no_sylvester_tail (b : ℕ → ℕ)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (N : ℕ) (hN : 1 ≤ N)
    (hsylv : ∀ k ≥ N, b (k + 1) = b k ^ 2 - b k + 1) : False := by
  let x : ℕ → ℝ := fun m => (b (N + m) : ℝ) - 1 / 2
  have hx_rec : ∀ m, x (m + 1) = x m ^ 2 + 1 / 4 := by
    intro m
    dsimp [x]
    have h1 : b (N + (m + 1)) = b (N + m) ^ 2 - b (N + m) + 1 := by
      rw [← Nat.add_assoc]
      exact hsylv (N + m) (Nat.le_add_right N m)
    rw [h1]
    have hle : b (N + m) ≤ b (N + m) ^ 2 := by
      simpa using Nat.le_self_pow (by norm_num : 2 ≠ 0) (b (N + m))
    push_cast [Nat.cast_sub hle]
    ring
  have hpow_eq : ∀ m, (2 : ℝ) ^ (2 ^ (N + m)) = ((2 : ℝ) ^ (2 ^ N)) ^ (2 ^ m) := by
    intro m
    rw [pow_add, pow_mul]
  have h2N_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 ^ N) := by
    have h2N : 2 ≤ 2 ^ N := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hN
    have h4 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 ^ N) :=
      pow_le_pow_right₀ (by norm_num) h2N
    linarith
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ N) := by positivity
  by_cases hcase : 2 ^ (2 ^ N) < b N
  · have hbN : (2 : ℝ) ^ (2 ^ N) + 1 ≤ (b N : ℝ) := by
      have : 2 ^ (2 ^ N) + 1 ≤ b N := hcase
      exact_mod_cast this
    let c : ℝ := (2 : ℝ) ^ (2 ^ N) + 1 / 2
    have hx_ge : ∀ m, c ^ (2 ^ m) ≤ x m := by
      intro m
      induction m with
      | zero =>
        simp only [pow_zero, pow_one, x, c, add_zero]
        linarith
      | succ m ih =>
        have hcpow : c ^ (2 ^ (m + 1)) = (c ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
        rw [hx_rec m, hcpow]
        have hcm : 0 ≤ c ^ (2 ^ m) := by positivity
        nlinarith
    have hev : ∀ᶠ n in Filter.atTop, (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) < 2 :=
      hlim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨M, hM⟩
    let m : ℕ := max M (2 ^ N + 1)
    have hm1 : M ≤ N + m := by omega
    have hm2 : 2 ^ N + 1 ≤ m := le_max_right _ _
    have hlt : (b (N + m) : ℝ) / (2 : ℝ) ^ (2 ^ (N + m)) < 2 := hM (N + m) hm1
    have hdiv : (c / (2 : ℝ) ^ (2 ^ N)) ^ (2 ^ m) ≤ (b (N + m) : ℝ) / (2 : ℝ) ^ (2 ^ (N + m)) := by
      rw [hpow_eq m, div_pow]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := hx_ge m
      dsimp [x] at this
      linarith
    let δ : ℝ := 1 / (2 * (2 : ℝ) ^ (2 ^ N))
    have hδ_pos : 0 < δ := by positivity
    have hcr : c / (2 : ℝ) ^ (2 ^ N) = 1 + δ := by
      dsimp [c, δ]
      field_simp
    have hbern : 1 + ((2 ^ m : ℕ) : ℝ) * δ ≤ (1 + δ) ^ (2 ^ m) :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) (2 ^ m)
    have h2m_ge : 2 * (2 : ℝ) ^ (2 ^ N) ≤ ((2 ^ m : ℕ) : ℝ) := by
      have hnat : 2 ^ (2 ^ N + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
      have hreal : ((2 ^ (2 ^ N + 1) : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [pow_succ] at hreal ⊢
      linarith
    have hmul : 1 ≤ ((2 ^ m : ℕ) : ℝ) * δ := by
      dsimp [δ]
      rw [mul_one_div, one_le_div (by positivity)]
      exact h2m_ge
    rw [hcr] at hdiv
    linarith
  · have hle_case : b N ≤ 2 ^ (2 ^ N) := not_lt.mp hcase
    have hbN : (b N : ℝ) ≤ (2 : ℝ) ^ (2 ^ N) := by exact_mod_cast hle_case
    let d : ℝ := (2 : ℝ) ^ (2 ^ N) - 1 / 4
    have hd_ge : (7 / 4 : ℝ) ≤ d := by dsimp [d]; linarith
    have hd_ge1 : (1 : ℝ) ≤ d := by linarith
    have hd_pow_ge : ∀ m, (7 / 4 : ℝ) ≤ d ^ (2 ^ m) := by
      intro m
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      calc (7 / 4 : ℝ) ≤ d := hd_ge
        _ = d ^ 1 := (pow_one d).symm
        _ ≤ d ^ (2 ^ m) := pow_le_pow_right₀ hd_ge1 h1
    have hx_le : ∀ m, x m ≤ d ^ (2 ^ m) - 1 / 4 := by
      intro m
      induction m with
      | zero =>
        simp only [pow_zero, pow_one, x, d, add_zero]
        linarith
      | succ m ih =>
        have hdpow : d ^ (2 ^ (m + 1)) = (d ^ (2 ^ m)) ^ 2 := by rw [pow_succ, pow_mul]
        rw [hx_rec m, hdpow]
        have hx_lo : -(1 / 2 : ℝ) ≤ x m := by
          dsimp [x]
          have : (0 : ℝ) ≤ (b (N + m) : ℝ) := Nat.cast_nonneg _
          linarith
        have hdm : (7 / 4 : ℝ) ≤ d ^ (2 ^ m) := hd_pow_ge m
        nlinarith
    have hev : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) < (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) :=
      hlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨M, hM⟩
    let m : ℕ := max M (2 ^ N + 4)
    have hm1 : M ≤ N + m := by omega
    have hm2 : 2 ^ N + 4 ≤ m := le_max_right _ _
    have hgt : (1 / 2 : ℝ) < (b (N + m) : ℝ) / (2 : ℝ) ^ (2 ^ (N + m)) := hM (N + m) hm1
    have hdiv : (b (N + m) : ℝ) / (2 : ℝ) ^ (2 ^ (N + m)) ≤
        (d / (2 : ℝ) ^ (2 ^ N)) ^ (2 ^ m) + (1 / 4 : ℝ) / (2 : ℝ) ^ (2 ^ (N + m)) := by
      rw [hpow_eq m, div_pow, ← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := hx_le m
      dsimp [x] at this
      linarith
    let ρ : ℝ := d / (2 : ℝ) ^ (2 ^ N)
    have hρ_pos : 0 < ρ := by
      dsimp [ρ, d]
      apply div_pos (by linarith) h2N_pos
    have hρ_lt1 : ρ < 1 := by
      dsimp [ρ, d]
      rw [div_lt_one h2N_pos]
      linarith
    have hinv_sub : 1 / (4 * (2 : ℝ) ^ (2 ^ N)) ≤ ρ⁻¹ - 1 := by
      have h1 : 1 - ρ = 1 / (4 * (2 : ℝ) ^ (2 ^ N)) := by
        dsimp [ρ, d]
        field_simp
        ring
      have h2 : ρ⁻¹ - 1 = (1 - ρ) / ρ := by
        field_simp
      rw [h2, ← h1, le_div_iff₀ hρ_pos]
      nlinarith
    have hinv_nonneg : 0 ≤ ρ⁻¹ - 1 := by
      have hpos : (0 : ℝ) < 1 / (4 * (2 : ℝ) ^ (2 ^ N)) := by positivity
      linarith
    have hbern : 1 + ((2 ^ m : ℕ) : ℝ) * (ρ⁻¹ - 1) ≤ (1 + (ρ⁻¹ - 1)) ^ (2 ^ m) :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ρ⁻¹ - 1) (2 ^ m)
    have h2m_ge : 16 * (2 : ℝ) ^ (2 ^ N) ≤ ((2 ^ m : ℕ) : ℝ) := by
      have hnat : 2 ^ (2 ^ N + 4) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm2
      have hreal : ((2 ^ (2 ^ N + 4) : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast [pow_add] at hreal ⊢

      linarith
    have h5 : (5 : ℝ) ≤ ρ⁻¹ ^ (2 ^ m) := by
      have h1 : 1 + (ρ⁻¹ - 1) = ρ⁻¹ := by ring
      rw [h1] at hbern
      have hmul : (4 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) * (ρ⁻¹ - 1) := by
        have hstep : ((2 ^ m : ℕ) : ℝ) * (1 / (4 * (2 : ℝ) ^ (2 ^ N))) ≤ ((2 ^ m : ℕ) : ℝ) * (ρ⁻¹ - 1) :=
          mul_le_mul_of_nonneg_left hinv_sub (by positivity)
        have hval : (4 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) * (1 / (4 * (2 : ℝ) ^ (2 ^ N))) := by
          rw [mul_one_div, le_div_iff₀ (by positivity)]
          linarith
        linarith
      linarith
    have hρ_pow : ρ ^ (2 ^ m) ≤ 1 / 5 := by
      rw [inv_pow] at h5
      have hpos : 0 < ρ ^ (2 ^ m) := by positivity
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 5)]
      rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 5) hpos] at h5
      linarith
    have htail : (1 / 4 : ℝ) / (2 : ℝ) ^ (2 ^ (N + m)) ≤ 1 / 16 := by
      have hge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (N + m)) := by
        have hle : 2 ^ N ≤ 2 ^ (N + m) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right N m)
        calc (4 : ℝ) ≤ (2 : ℝ) ^ (2 ^ N) := h2N_ge4
          _ ≤ (2 : ℝ) ^ (2 ^ (N + m)) := pow_le_pow_right₀ (by norm_num) hle
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith

private lemma c2_reduced_tail_exists (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hsumm : Summable (fun n => (1 : ℝ) / (b n : ℝ)))
    (q : ℚ) (hq : (∑' n, (1 : ℝ) / (b n : ℝ)) = (q : ℝ)) :
    ∃ u v : ℕ → ℕ,
      (∀ n, 0 < u n) ∧ (∀ n, 0 < v n) ∧ (∀ n, Nat.Coprime (u n) (v n)) ∧
      (∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ)) ∧
      (∀ n, v n < u n * b n) ∧
      (∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n)) ∧
      (∀ n, v (n + 1) = (v n * b n) / Nat.gcd (u n * b n - v n) (v n * b n)) := by
  let rQ : ℕ → ℚ := fun n => q - ∑ k ∈ Finset.range n, (1 : ℚ) / (b k : ℚ)
  have htail_eq : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (rQ n : ℝ) := by
    intro n
    have hsplit := hsumm.sum_add_tsum_nat_add n
    have hcomm : (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = ∑' k, (1 : ℝ) / (b (k + n) : ℝ) :=
      tsum_congr (fun k => by rw [Nat.add_comm])
    rw [hcomm]
    dsimp [rQ]
    push_cast
    linarith
  have hrQ_pos : ∀ n, (0 : ℚ) < rQ n := by
    intro n
    have hreal_pos : (0 : ℝ) < (rQ n : ℝ) := by
      rw [← htail_eq n]
      have hshift : Summable (fun k => (1 : ℝ) / (b (n + k) : ℝ)) := by
        have h1 := (summable_nat_add_iff n).mpr hsumm
        exact h1.congr (fun k => by rw [Nat.add_comm])
      have hge : (1 : ℝ) / (b n : ℝ) ≤ ∑' k, (1 : ℝ) / (b (n + k) : ℝ) := by
        simpa using hshift.le_tsum 0 (fun k _ => by positivity)
      have h0 : (0 : ℝ) < 1 / (b n : ℝ) := by
        have : (0 : ℝ) < (b n : ℝ) := Nat.cast_pos.mpr (hpos n)
        positivity
      linarith
    exact_mod_cast hreal_pos
  let u : ℕ → ℕ := fun n => (rQ n).num.toNat
  let v : ℕ → ℕ := fun n => (rQ n).den
  have hnum_pos : ∀ n, 0 < (rQ n).num := fun n => Rat.num_pos.mpr (hrQ_pos n)
  have hu_pos : ∀ n, 0 < u n := fun n => by
    dsimp [u]
    have := hnum_pos n
    omega
  have hv_pos : ∀ n, 0 < v n := fun n => (rQ n).pos
  have hu_cast_int : ∀ n, ((u n : ℕ) : ℤ) = (rQ n).num := fun n => by
    dsimp [u]
    have := hnum_pos n
    omega
  have hcop : ∀ n, Nat.Coprime (u n) (v n) := fun n => by
    have hr := (rQ n).reduced
    have habs : (rQ n).num.natAbs = u n := by
      dsimp [u]
      have := hnum_pos n
      omega
    rwa [habs] at hr
  have hsum_uv : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ) := fun n => by
    rw [htail_eq n, Rat.cast_def]
    congr 1
    exact_mod_cast (hu_cast_int n).symm
  have hrQ_step : ∀ n, rQ (n + 1) = rQ n - 1 / (b n : ℚ) := fun n => by
    dsimp [rQ]
    rw [Finset.sum_range_succ]
    ring
  have hlt : ∀ n, v n < u n * b n := by
    intro n
    have h1 : (0 : ℚ) < rQ n - 1 / (b n : ℚ) := by
      rw [← hrQ_step n]
      exact hrQ_pos (n + 1)
    have hrn : rQ n = (u n : ℚ) / (v n : ℚ) := by
      have hcast := Rat.num_div_den (rQ n)
      rw [← hcast]
      congr 1
      exact_mod_cast (hu_cast_int n).symm
    rw [hrn] at h1
    have hvn : (0 : ℚ) < (v n : ℚ) := Nat.cast_pos.mpr (hv_pos n)
    have hbn : (0 : ℚ) < (b n : ℚ) := Nat.cast_pos.mpr (hpos n)
    have hmul : (0 : ℚ) < ((u n : ℚ) / (v n : ℚ) - 1 / (b n : ℚ)) * ((v n : ℚ) * (b n : ℚ)) :=
      mul_pos h1 (mul_pos hvn hbn)
    have hsimp : ((u n : ℚ) / (v n : ℚ) - 1 / (b n : ℚ)) * ((v n : ℚ) * (b n : ℚ)) =
        (u n : ℚ) * (b n : ℚ) - (v n : ℚ) := by
      field_simp
    rw [hsimp] at hmul
    have hqlt : (v n : ℚ) < (u n : ℚ) * (b n : ℚ) := by linarith
    exact_mod_cast hqlt
  have hstep_uv : ∀ n,
      u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n) ∧
      v (n + 1) = (v n * b n) / Nat.gcd (u n * b n - v n) (v n * b n) := by
    intro n
    set A := u n * b n - v n
    set B := v n * b n
    set G := Nat.gcd A B
    have hA_pos : 0 < A := Nat.sub_pos_of_lt (hlt n)
    have hB_pos : 0 < B := Nat.mul_pos (hv_pos n) (hpos n)
    have hG_pos : 0 < G := Nat.gcd_pos_of_pos_left B hA_pos
    have hcop_AB : Nat.Coprime (A / G) (B / G) := Nat.coprime_div_gcd_div_gcd hG_pos
    have hr_eq : ((u (n + 1) : ℚ) / (v (n + 1) : ℚ)) = (A : ℚ) / (B : ℚ) := by
      have hr1 : rQ (n + 1) = (u (n + 1) : ℚ) / (v (n + 1) : ℚ) := by
        rw [← Rat.num_div_den (rQ (n + 1))]
        congr 1
        exact_mod_cast (hu_cast_int (n + 1)).symm
      have hr0 : rQ n = (u n : ℚ) / (v n : ℚ) := by
        rw [← Rat.num_div_den (rQ n)]
        congr 1
        exact_mod_cast (hu_cast_int n).symm
      rw [← hr1, hrQ_step n, hr0]
      have hvn : (v n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hv_pos n))
      have hbn : (b n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hpos n))
      have hA_cast : (A : ℚ) = (u n : ℚ) * (b n : ℚ) - (v n : ℚ) := by
        dsimp [A]
        rw [Nat.cast_sub (le_of_lt (hlt n)), Nat.cast_mul]
      have hB_cast : (B : ℚ) = (v n : ℚ) * (b n : ℚ) := by
        dsimp [B]
        rw [Nat.cast_mul]
      rw [hA_cast, hB_cast]
      field_simp
    have hcross_nat : u (n + 1) * B = A * v (n + 1) := by
      have hv1 : (v (n + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hv_pos (n + 1)))
      have hB0 : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hB_pos)
      have hq : (u (n + 1) : ℚ) * (B : ℚ) = (A : ℚ) * (v (n + 1) : ℚ) := by
        field_simp at hr_eq
        linarith
      exact_mod_cast hq
    have hcross_div : u (n + 1) * (B / G) = (A / G) * v (n + 1) := by
      have h1 : u (n + 1) * (B / G) * G = (A / G) * v (n + 1) * G := by
        rw [mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right A B), hcross_nat,
            mul_right_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left A B)]
      exact Nat.eq_of_mul_eq_mul_right hG_pos h1
    have hd1 : u (n + 1) ∣ A / G := by
      have hd : u (n + 1) ∣ (A / G) * v (n + 1) := ⟨B / G, hcross_div.symm⟩
      exact (hcop (n + 1)).dvd_of_dvd_mul_right hd
    have hd2 : A / G ∣ u (n + 1) := by
      have hd : A / G ∣ u (n + 1) * (B / G) := ⟨v (n + 1), hcross_div⟩
      exact hcop_AB.dvd_of_dvd_mul_right hd
    have hu_eq : u (n + 1) = A / G := Nat.dvd_antisymm hd1 hd2
    have hv_eq : v (n + 1) = B / G := by
      rw [hu_eq] at hcross_div
      have hAG_pos : 0 < A / G := by
        rw [← hu_eq]
        exact hu_pos (n + 1)
      exact (Nat.eq_of_mul_eq_mul_left hAG_pos hcross_div).symm
    exact ⟨hu_eq, hv_eq⟩
  exact ⟨u, v, hu_pos, hv_pos, hcop, hsum_uv, hlt,
    fun n => (hstep_uv n).1, fun n => (hstep_uv n).2⟩

private lemma c3_reduced_ratio_tendsto_one (b u v : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n) :
    Filter.Tendsto (fun n => ((u n * b n - v n : ℕ) : ℝ) / (u n : ℝ)) Filter.atTop (nhds 1) := by
  have hsumm : Summable (fun n => (1 : ℝ) / (b n : ℝ)) := c2_summable_inv b hpos hlim
  have hsumm_shift : ∀ n, Summable (fun k => (1 : ℝ) / (b (n + k) : ℝ)) := fun n =>
    hsumm.comp_injective (add_right_injective n)
  have hr_step : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) =
      (1 : ℝ) / (b n : ℝ) + (∑' k, (1 : ℝ) / (b (n + 1 + k) : ℝ)) := by
    intro n
    rw [(hsumm_shift n).tsum_eq_zero_add]
    simp only [add_zero]
    congr 1
    apply tsum_congr
    intro k
    have hk : n + (k + 1) = n + 1 + k := by omega
    rw [hk]
  have h_br_tendsto : Filter.Tendsto
      (fun n => (b n : ℝ) * (∑' k, (1 : ℝ) / (b (n + k) : ℝ))) Filter.atTop (nhds 1) := by
    have h_ev : ∀ᶠ n in Filter.atTop,
        (1 / 2 : ℝ) ≤ (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n)) ∧
        (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n)) ≤ 2 := by
      have h1 : ∀ᶠ n in Filter.atTop,
          |(b n : ℝ) / ((2 : ℝ) ^ (2 ^ n)) - 1| < (1 / 2 : ℝ) := by
        have hm := (Metric.tendsto_atTop.1 hlim) (1 / 2 : ℝ) (by norm_num)
        filter_upwards [Filter.eventually_atTop.2 hm] with n hn
        simpa only [Real.dist_eq] using hn
      filter_upwards [h1] with n hn
      rw [abs_lt] at hn
      constructor <;> linarith
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h_ev
    have h_tail_zero : Filter.Tendsto
        (fun n => (b n : ℝ) * (∑' k, (1 : ℝ) / (b (n + 1 + k) : ℝ))) Filter.atTop (nhds 0) := by
      have h_upper_zero : Filter.Tendsto (fun n : ℕ => (8 : ℝ) / ((2 : ℝ) ^ (2 ^ n)))
          Filter.atTop (nhds 0) := by
        have h_geom : Filter.Tendsto (fun n : ℕ => (8 : ℝ) * ((1 / 2 : ℝ) ^ n))
            Filter.atTop (nhds 0) := by
          simpa only [mul_zero] using
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
              (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (8 : ℝ)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_geom ?_ ?_
        · exact Filter.Eventually.of_forall (fun n => by positivity)
        · refine Filter.Eventually.of_forall (fun n => ?_)
          have hpow : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 ^ n) := by
            exact pow_le_pow_right₀ (by norm_num) (Nat.lt_two_pow_self.le)
          have hpos2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
          have hpos22 : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
          rw [one_div, inv_pow, div_le_iff₀ hpos22]
          calc (8 : ℝ) = (8 : ℝ) * ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ n := by field_simp
            _ ≤ (8 : ℝ) * ((2 : ℝ) ^ n)⁻¹ * (2 : ℝ) ^ (2 ^ n) := by gcongr
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper_zero ?_ ?_
      · refine Filter.Eventually.of_forall (fun n => ?_)
        apply mul_nonneg (Nat.cast_nonneg _)
        exact tsum_nonneg (fun k => by positivity)
      · refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
        have hbn_le : (b n : ℝ) ≤ 2 * (2 : ℝ) ^ (2 ^ n) := by
          have h2 := (hN n hn).2
          rwa [div_le_iff₀ (by positivity)] at h2
        have hexp_all : ∀ k : ℕ, 2 ^ (n + 1) + k ≤ 2 ^ (n + 1 + k) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have h1 : 1 ≤ 2 ^ (n + 1 + k) := Nat.one_le_two_pow
            have hpow_step : 2 ^ (n + 1 + (k + 1)) = 2 ^ (n + 1 + k) * 2 := by
              rw [show n + 1 + (k + 1) = (n + 1 + k) + 1 by omega, pow_succ]
            omega
        have hterm : ∀ k : ℕ, (1 : ℝ) / (b (n + 1 + k) : ℝ) ≤
            (2 / ((2 : ℝ) ^ (2 ^ (n + 1)))) * ((1 / 2 : ℝ) ^ k) := by
          intro k
          have hm : N ≤ n + 1 + k := by omega
          have hlow := (hN (n + 1 + k) hm).1
          rw [le_div_iff₀ (by positivity)] at hlow
          have hpow_le : (2 : ℝ) ^ (2 ^ (n + 1)) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 ^ (n + 1 + k)) := by
            rw [← pow_add]
            exact pow_le_pow_right₀ (by norm_num) (hexp_all k)
          have hbm_pos : (0 : ℝ) < (b (n + 1 + k) : ℝ) := Nat.cast_pos.2 (hpos _)
          rw [div_le_iff₀ hbm_pos]
          have h_rhs : (2 / (2 : ℝ) ^ (2 ^ (n + 1))) * (1 / 2 : ℝ) ^ k * (b (n + 1 + k) : ℝ) ≥
              (2 / (2 : ℝ) ^ (2 ^ (n + 1))) * (1 / 2 : ℝ) ^ k *
                ((1 / 2 : ℝ) * (2 : ℝ) ^ (2 ^ (n + 1 + k))) := by gcongr
          have h_eq : (2 / (2 : ℝ) ^ (2 ^ (n + 1))) * (1 / 2 : ℝ) ^ k *
              ((1 / 2 : ℝ) * ((2 : ℝ) ^ (2 ^ (n + 1)) * (2 : ℝ) ^ k)) = 1 := by
            have h1 : (2 : ℝ) ^ (2 ^ (n + 1)) ≠ 0 := by positivity
            have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
            rw [one_div, inv_pow]
            field_simp
          calc (1 : ℝ) = (2 / (2 : ℝ) ^ (2 ^ (n + 1))) * (1 / 2 : ℝ) ^ k *
                ((1 / 2 : ℝ) * ((2 : ℝ) ^ (2 ^ (n + 1)) * (2 : ℝ) ^ k)) := h_eq.symm
            _ ≤ (2 / (2 : ℝ) ^ (2 ^ (n + 1))) * (1 / 2 : ℝ) ^ k *
                ((1 / 2 : ℝ) * (2 : ℝ) ^ (2 ^ (n + 1 + k))) := by gcongr
            _ ≤ (2 / (2 : ℝ) ^ (2 ^ (n + 1))) * (1 / 2 : ℝ) ^ k * (b (n + 1 + k) : ℝ) := h_rhs
        have htsum_le : (∑' k, (1 : ℝ) / (b (n + 1 + k) : ℝ)) ≤
            4 / ((2 : ℝ) ^ (2 ^ (n + 1))) := by
          have h1 := (hsumm_shift (n + 1)).tsum_le_tsum hterm
            (summable_geometric_two.mul_left _)
          rw [tsum_mul_left, tsum_geometric_two] at h1
          calc (∑' k, (1 : ℝ) / (b (n + 1 + k) : ℝ))
              ≤ (2 / ((2 : ℝ) ^ (2 ^ (n + 1)))) * 2 := h1
            _ = 4 / ((2 : ℝ) ^ (2 ^ (n + 1))) := by ring
        have hpow_sq : (2 : ℝ) ^ (2 ^ (n + 1)) = ((2 : ℝ) ^ (2 ^ n)) ^ 2 := by
          rw [← pow_mul, pow_succ]
        calc (b n : ℝ) * (∑' k, (1 : ℝ) / (b (n + 1 + k) : ℝ))
            ≤ (2 * (2 : ℝ) ^ (2 ^ n)) * (4 / ((2 : ℝ) ^ (2 ^ (n + 1)))) := by gcongr
          _ = 8 / ((2 : ℝ) ^ (2 ^ n)) := by
              rw [hpow_sq]
              have h2n : (2 : ℝ) ^ (2 ^ n) ≠ 0 := by positivity
              field_simp
              ring
    have h_eq : ∀ n, (b n : ℝ) * (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) =
        1 + (b n : ℝ) * (∑' k, (1 : ℝ) / (b (n + 1 + k) : ℝ)) := by
      intro n
      rw [hr_step n, mul_add]
      have hbn : (b n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hpos n).ne'
      field_simp
    simp_rw [h_eq]
    simpa only [add_zero] using h_tail_zero.const_add (1 : ℝ)
  have h_b_sq_ratio : Filter.Tendsto
      (fun n => ((b n : ℝ) ^ 2) / (b (n + 1) : ℝ)) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun n => ((b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) ^ 2)
        Filter.atTop (nhds 1) := by
      simpa only [one_pow] using hlim.pow 2
    have h2 : Filter.Tendsto (fun n => (b (n + 1) : ℝ) / ((2 : ℝ) ^ (2 ^ (n + 1))))
        Filter.atTop (nhds 1) :=
      hlim.comp (Filter.tendsto_add_atTop_nat 1)
    have h3 : Filter.Tendsto
        (fun n => (((b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) ^ 2) /
          ((b (n + 1) : ℝ) / ((2 : ℝ) ^ (2 ^ (n + 1)))))
        Filter.atTop (nhds 1) := by
      have hdiv := h1.div h2 one_ne_zero
      rw [div_one] at hdiv
      exact hdiv.congr (fun n => Pi.div_apply _ _ n)
    refine h3.congr (fun n => ?_)
    have hpow_sq : (2 : ℝ) ^ (2 ^ (n + 1)) = ((2 : ℝ) ^ (2 ^ n)) ^ 2 := by
      rw [← pow_mul, pow_succ]
    have h2n : (2 : ℝ) ^ (2 ^ n) ≠ 0 := by positivity
    have hbn1 : (b (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hpos (n + 1)).ne'
    rw [hpow_sq]
    field_simp
  have h_br_ratio : Filter.Tendsto
      (fun n => ((b (n + 1) : ℝ) * (∑' k, (1 : ℝ) / (b (n + 1 + k) : ℝ))) /
        ((b n : ℝ) * (∑' k, (1 : ℝ) / (b (n + k) : ℝ)))) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto
        (fun n => (b (n + 1) : ℝ) * (∑' k, (1 : ℝ) / (b (n + 1 + k) : ℝ)))
        Filter.atTop (nhds 1) :=
      h_br_tendsto.comp (Filter.tendsto_add_atTop_nat 1)
    have hdiv := h1.div h_br_tendsto one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr (fun n => Pi.div_apply _ _ n)
  have h_prod : Filter.Tendsto
      (fun n => (((b n : ℝ) ^ 2) / (b (n + 1) : ℝ)) *
        (((b (n + 1) : ℝ) * (∑' k, (1 : ℝ) / (b (n + 1 + k) : ℝ))) /
          ((b n : ℝ) * (∑' k, (1 : ℝ) / (b (n + k) : ℝ))))) Filter.atTop (nhds 1) := by
    simpa only [mul_one] using h_b_sq_ratio.mul h_br_ratio
  refine h_prod.congr (fun n => ?_)
  have hun : (u n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hu n).ne'
  have hvn : (v n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hv n).ne'
  have hbn : (b n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hpos n).ne'
  have hbn1 : (b (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hpos (n + 1)).ne'
  have hsub : ((u n * b n - v n : ℕ) : ℝ) = (u n : ℝ) * (b n : ℝ) - (v n : ℝ) := by
    rw [Nat.cast_sub (le_of_lt (hlt n)), Nat.cast_mul]
  have hrn : (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ) := hsum n
  have hrn1 : (∑' k, (1 : ℝ) / (b (n + 1 + k) : ℝ)) =
      (u n : ℝ) / (v n : ℝ) - (1 : ℝ) / (b n : ℝ) := by
    linarith [hr_step n, hrn]
  rw [hsub, hrn, hrn1]
  field_simp

private lemma c3_u_tendsto_atTop (b u v : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n) (hcop : ∀ n, Nat.Coprime (u n) (v n))
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = (v n * b n) / Nat.gcd (u n * b n - v n) (v n * b n)) :
    Filter.Tendsto u Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  by_contra hnot
  push Not at hnot
  obtain ⟨K, hK⟩ := hnot
  have hrat := c3_reduced_ratio_tendsto_one b u v hpos hlim hu hv hsum hlt
  have hε : (0 : ℝ) < 1 / (2 * ((K : ℝ) + 1)) := by positivity
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.1 hrat) (1 / (2 * ((K : ℝ) + 1))) hε
  obtain ⟨n0, hn0_ge, hn0_lt⟩ := hK (max N0 1)
  have hlock : ∀ m, N0 ≤ m → u m ≤ K →
      u m = 1 ∧ v m = b m - 1 ∧ u (m + 1) = 1 ∧ v (m + 1) = (b m - 1) * b m := by
    intro m hm hule
    have hdist := hN0 m hm
    rw [Real.dist_eq] at hdist
    have hum_pos : (0 : ℝ) < (u m : ℝ) := Nat.cast_pos.2 (hu m)
    have hdiff : |((u m * b m - v m : ℕ) : ℝ) - (u m : ℝ)| < (1 / 2 : ℝ) := by
      have h1 : |((u m * b m - v m : ℕ) : ℝ) - (u m : ℝ)| =
          (u m : ℝ) * |((u m * b m - v m : ℕ) : ℝ) / (u m : ℝ) - 1| := by
        have hum_ne : (u m : ℝ) ≠ 0 := hum_pos.ne'
        have heq : ((u m * b m - v m : ℕ) : ℝ) - (u m : ℝ) =
            (u m : ℝ) * (((u m * b m - v m : ℕ) : ℝ) / (u m : ℝ) - 1) := by
          field_simp
        rw [heq, abs_mul, abs_of_pos hum_pos]
      rw [h1]
      have h2 : (u m : ℝ) ≤ (K : ℝ) + 1 := by
        have hle' : (u m : ℝ) ≤ (K : ℝ) := Nat.cast_le.2 hule
        linarith
      have hK1_ne : (K : ℝ) + 1 ≠ 0 := by positivity
      calc (u m : ℝ) * |((u m * b m - v m : ℕ) : ℝ) / (u m : ℝ) - 1|
          < (u m : ℝ) * (1 / (2 * ((K : ℝ) + 1))) := mul_lt_mul_of_pos_left hdist hum_pos
        _ ≤ ((K : ℝ) + 1) * (1 / (2 * ((K : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right h2 (le_of_lt hε)
        _ = 1 / 2 := by field_simp
    have heq_sub : u m * b m - v m = u m := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt1 | hgt1
      · have hle : ((u m * b m - v m : ℕ) : ℝ) + 1 ≤ (u m : ℝ) := by exact_mod_cast hlt1
        rw [abs_lt] at hdiff
        linarith
      · have hle : (u m : ℝ) + 1 ≤ ((u m * b m - v m : ℕ) : ℝ) := by exact_mod_cast hgt1
        rw [abs_lt] at hdiff
        linarith
    have hvm_eq : v m = u m * (b m - 1) := by
      have hltm := hlt m
      have hbm : 1 ≤ b m := hpos m
      zify [le_of_lt hltm, hbm] at heq_sub ⊢
      linarith
    have hdvd : u m ∣ v m := ⟨b m - 1, hvm_eq⟩
    have hum_one : u m = 1 :=
      Nat.eq_one_of_dvd_one ((hcop m).gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
    have hvm_b : v m = b m - 1 := by rw [hvm_eq, hum_one, one_mul]
    have hg_one : Nat.gcd (u m * b m - v m) (v m * b m) = 1 := by
      rw [heq_sub, hum_one, Nat.gcd_one_left]
    have hu1 : u (m + 1) = 1 := by rw [hu_step m, hg_one, Nat.div_one, heq_sub, hum_one]
    have hv1 : v (m + 1) = (b m - 1) * b m := by
      rw [hv_step m, hg_one, Nat.div_one, hvm_b]
    exact ⟨hum_one, hvm_b, hu1, hv1⟩
  have hu_all : ∀ k, u (n0 + k) = 1 ∧ v (n0 + k) = b (n0 + k) - 1 := by
    intro k
    induction k with
    | zero =>
      have h := hlock n0 (le_trans (le_max_left _ _) hn0_ge) (le_of_lt hn0_lt)
      exact ⟨h.1, h.2.1⟩
    | succ k ih =>
      have hge : N0 ≤ n0 + k := le_trans (le_max_left _ _) (le_trans hn0_ge (Nat.le_add_right _ _))
      have hK_pos : 1 ≤ K := by
        have := hu n0
        omega
      have h1 := hlock (n0 + k) hge (by rw [ih.1]; exact hK_pos)
      have h2 := hlock (n0 + k + 1) (by omega) (by rw [h1.2.2.1]; exact hK_pos)
      exact ⟨h2.1, h2.2.1⟩
  have hsylv : ∀ k ≥ n0, b (k + 1) = b k ^ 2 - b k + 1 := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hge : N0 ≤ n0 + j := le_trans (le_max_left _ _) (le_trans hn0_ge (Nat.le_add_right _ _))
    have hK_pos : 1 ≤ K := by
      have := hu n0
      omega
    have h1 := hlock (n0 + j) hge (by rw [(hu_all j).1]; exact hK_pos)
    have h2 := (hu_all (j + 1)).2
    have hv_eq : b (n0 + j + 1) - 1 = (b (n0 + j) - 1) * b (n0 + j) := by
      have hidx : n0 + (j + 1) = n0 + j + 1 := by omega
      rw [← hidx, ← h2, hidx, h1.2.2.2]
    have hb1 : 1 ≤ b (n0 + j) := hpos _
    have hb2 : 1 ≤ b (n0 + j + 1) := hpos _
    have hsq : b (n0 + j) ≤ b (n0 + j) ^ 2 := by nlinarith
    zify [hb1, hb2, hsq] at hv_eq ⊢
    nlinarith
  exact c2_no_sylvester_tail b hlim n0 (le_trans (le_max_right _ _) hn0_ge) hsylv

private lemma c3_telescoping_prod (b u v : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (N M : ℕ) (hNM : N ≤ M) :
    let g : ℕ → ℕ := fun k => Nat.gcd (u k * b k - v k) (v k * b k)
    let r : ℕ → ℝ := fun k => (u k : ℝ) / (v k : ℝ)
    let c : ℕ → ℝ := fun k => (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))
    ((u M : ℝ) / (u N : ℝ)) * (∏ k ∈ Finset.Ico N M, (g k : ℝ)) =
      (((b M : ℝ) * r M) / ((b N : ℝ) * r N)) * (c N / c M) *
        (∏ k ∈ Finset.Ico N M, c k) := by
  dsimp only
  have hsumm : Summable (fun n => (1 : ℝ) / (b n : ℝ)) := c2_summable_inv b hpos hlim
  have hsumm_shift : ∀ n, Summable (fun k => (1 : ℝ) / (b (n + k) : ℝ)) := fun n =>
    hsumm.comp_injective (add_right_injective n)
  have hr_step : ∀ k, (u k : ℝ) / (v k : ℝ) =
      (1 : ℝ) / (b k : ℝ) + (u (k + 1) : ℝ) / (v (k + 1) : ℝ) := by
    intro k
    rw [← hsum k, ← hsum (k + 1), (hsumm_shift k).tsum_eq_zero_add]
    simp only [add_zero]
    congr 1
    apply tsum_congr
    intro j
    have hj : k + (j + 1) = k + 1 + j := by omega
    rw [hj]
  induction M, hNM using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
    have huN : (u N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hu N).ne'
    have hvN : (v N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hv N).ne'
    have hbN : (b N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hpos N).ne'
    have h2N : (2 : ℝ) ^ (2 ^ N) ≠ 0 := by positivity
    field_simp
  | succ m hNm ih =>
    rw [Finset.prod_Ico_succ_top hNm, Finset.prod_Ico_succ_top hNm]
    have hu_nat : u (m + 1) * Nat.gcd (u m * b m - v m) (v m * b m) = u m * b m - v m := by
      rw [hu_step m]
      exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hu_real : (u (m + 1) : ℝ) * (Nat.gcd (u m * b m - v m) (v m * b m) : ℝ) =
        (u m : ℝ) * (b m : ℝ) - (v m : ℝ) := by
      have h := congr_arg (fun x : ℕ => (x : ℝ)) hu_nat
      simp only [Nat.cast_mul, Nat.cast_sub (le_of_lt (hlt m))] at h
      exact h
    have hstep_eq : ((u (m + 1) : ℝ) * (Nat.gcd (u m * b m - v m) (v m * b m) : ℝ)) / (u m : ℝ) =
        (((b (m + 1) : ℝ) * ((u (m + 1) : ℝ) / (v (m + 1) : ℝ))) /
          ((b m : ℝ) * ((u m : ℝ) / (v m : ℝ)))) *
        ((((b m : ℝ) / ((2 : ℝ) ^ (2 ^ m))) ^ 2) /
          ((b (m + 1) : ℝ) / ((2 : ℝ) ^ (2 ^ (m + 1))))) := by
      rw [hu_real]
      have hpow_sq : (2 : ℝ) ^ (2 ^ (m + 1)) = ((2 : ℝ) ^ (2 ^ m)) ^ 2 := by
        rw [← pow_mul, pow_succ]
      have hum : (u m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hu m).ne'
      have hvm : (v m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hv m).ne'
      have hbm : (b m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hpos m).ne'
      have hbm1 : (b (m + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hpos (m + 1)).ne'
      have h2m : (2 : ℝ) ^ (2 ^ m) ≠ 0 := by positivity
      have hr1 : (u (m + 1) : ℝ) / (v (m + 1) : ℝ) =
          (u m : ℝ) / (v m : ℝ) - (1 : ℝ) / (b m : ℝ) := by linarith [hr_step m]
      rw [hr1, hpow_sq]
      field_simp
    have huN : (u N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hu N).ne'
    have hum : (u m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hu m).ne'
    have hvm : (v m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hv m).ne'
    have hvN : (v N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hv N).ne'
    have hbm : (b m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hpos m).ne'
    have hbN : (b N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hpos N).ne'
    have hbm1 : (b (m + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hpos (m + 1)).ne'
    have h2m : (2 : ℝ) ^ (2 ^ m) ≠ 0 := by positivity
    have h2m1 : (2 : ℝ) ^ (2 ^ (m + 1)) ≠ 0 := by positivity
    have h2N : (2 : ℝ) ^ (2 ^ N) ≠ 0 := by positivity
    calc ((u (m + 1) : ℝ) / (u N : ℝ)) *
          ((∏ k ∈ Finset.Ico N m, (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ)) *
            (Nat.gcd (u m * b m - v m) (v m * b m) : ℝ))
        = (((u m : ℝ) / (u N : ℝ)) *
            (∏ k ∈ Finset.Ico N m, (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ))) *
          (((u (m + 1) : ℝ) * (Nat.gcd (u m * b m - v m) (v m * b m) : ℝ)) / (u m : ℝ)) := by
            field_simp
      _ = ((((b m : ℝ) * ((u m : ℝ) / (v m : ℝ))) / ((b N : ℝ) * ((u N : ℝ) / (v N : ℝ)))) *
            (((b N : ℝ) / ((2 : ℝ) ^ (2 ^ N))) / ((b m : ℝ) / ((2 : ℝ) ^ (2 ^ m)))) *
            (∏ k ∈ Finset.Ico N m, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k)))) *
          ((((b (m + 1) : ℝ) * ((u (m + 1) : ℝ) / (v (m + 1) : ℝ))) /
            ((b m : ℝ) * ((u m : ℝ) / (v m : ℝ)))) *
            ((((b m : ℝ) / ((2 : ℝ) ^ (2 ^ m))) ^ 2) /
              ((b (m + 1) : ℝ) / ((2 : ℝ) ^ (2 ^ (m + 1)))))) := by
            rw [ih, hstep_eq]
      _ = (((b (m + 1) : ℝ) * ((u (m + 1) : ℝ) / (v (m + 1) : ℝ))) /
            ((b N : ℝ) * ((u N : ℝ) / (v N : ℝ)))) *
          (((b N : ℝ) / ((2 : ℝ) ^ (2 ^ N))) / ((b (m + 1) : ℝ) / ((2 : ℝ) ^ (2 ^ (m + 1))))) *
          ((∏ k ∈ Finset.Ico N m, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) *
            ((b m : ℝ) / ((2 : ℝ) ^ (2 ^ m)))) := by
            field_simp

private lemma c3_prod_ratio_tendsto_atTop (b u v : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n) (hcop : ∀ n, Nat.Coprime (u n) (v n))
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = (v n * b n) / Nat.gcd (u n * b n - v n) (v n * b n)) :
    Filter.Tendsto (fun M => ∏ k ∈ Finset.range M, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k)))
      Filter.atTop Filter.atTop := by
  have hu_top := c3_u_tendsto_atTop b u v hpos hlim hu hv hcop hsum hlt hu_step hv_step
  have hrat := c3_reduced_ratio_tendsto_one b u v hpos hlim hu hv hsum hlt
  have h_br_le : ∀ᶠ M in Filter.atTop, (b M : ℝ) * ((u M : ℝ) / (v M : ℝ)) ≤ 2 := by
    have h_ev : ∀ᶠ M in Filter.atTop,
        |((u M * b M - v M : ℕ) : ℝ) / (u M : ℝ) - 1| < (1 / 2 : ℝ) := by
      have hm := (Metric.tendsto_atTop.1 hrat) (1 / 2 : ℝ) (by norm_num)
      filter_upwards [Filter.eventually_atTop.2 hm] with M hM
      simpa only [Real.dist_eq] using hM
    have hb_ge3 : ∀ᶠ M in Filter.atTop, (3 : ℝ) ≤ (b M : ℝ) := by
      have h1 : ∀ᶠ M in Filter.atTop, (1 / 2 : ℝ) ≤ (b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)) := by
        have hm := (Metric.tendsto_atTop.1 hlim) (1 / 2 : ℝ) (by norm_num)
        filter_upwards [Filter.eventually_atTop.2 hm] with M hM
        rw [Real.dist_eq, abs_lt] at hM
        linarith
      filter_upwards [h1, Filter.eventually_ge_atTop 3] with M hM hM3
      rw [le_div_iff₀ (by positivity)] at hM
      have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (2 ^ M) := by
        have h2m : 3 ≤ 2 ^ M := by
          calc 3 ≤ 2 ^ 3 := by norm_num
            _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM3
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (2 : ℝ) ^ (2 ^ M) := pow_le_pow_right₀ (by norm_num) h2m
      linarith
    filter_upwards [h_ev, hb_ge3] with M hM hbM
    rw [abs_lt] at hM
    have hsub : ((u M * b M - v M : ℕ) : ℝ) / (u M : ℝ) = (b M : ℝ) - (v M : ℝ) / (u M : ℝ) := by
      rw [Nat.cast_sub (le_of_lt (hlt M)), Nat.cast_mul]
      have hum : (u M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hu M).ne'
      field_simp
    have hvu : (b M : ℝ) - 3 / 2 < (v M : ℝ) / (u M : ℝ) := by linarith
    have hbm_le : (b M : ℝ) ≤ 2 * ((v M : ℝ) / (u M : ℝ)) := by linarith
    have huM_pos : (0 : ℝ) < (u M : ℝ) := Nat.cast_pos.2 (hu M)
    have hvM_pos : (0 : ℝ) < (v M : ℝ) := Nat.cast_pos.2 (hv M)
    rw [mul_div_assoc', div_le_iff₀ hvM_pos]
    have h1 := mul_le_mul_of_nonneg_right hbm_le (le_of_lt huM_pos)
    have h2 : 2 * ((v M : ℝ) / (u M : ℝ)) * (u M : ℝ) = 2 * (v M : ℝ) := by field_simp
    linarith
  have hc_ge : ∀ᶠ M in Filter.atTop, (1 / 2 : ℝ) ≤ (b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)) := by
    have hm := (Metric.tendsto_atTop.1 hlim) (1 / 2 : ℝ) (by norm_num)
    filter_upwards [Filter.eventually_atTop.2 hm] with M hM
    rw [Real.dist_eq, abs_lt] at hM
    linarith
  rw [Filter.tendsto_atTop_atTop]
  intro B
  have hb0_pos : (0 : ℝ) < (b 0 : ℝ) := Nat.cast_pos.2 (hpos 0)
  have hu0_pos : (0 : ℝ) < (u 0 : ℝ) := Nat.cast_pos.2 (hu 0)
  have hv0_pos : (0 : ℝ) < (v 0 : ℝ) := Nat.cast_pos.2 (hv 0)
  let C0 : ℝ := ((b 0 : ℝ) * ((u 0 : ℝ) / (v 0 : ℝ))) / ((b 0 : ℝ) / ((2 : ℝ) ^ (2 ^ 0)))
  have hC0_pos : 0 < C0 := by dsimp only [C0]; positivity
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (h_br_le.and hc_ge)
  obtain ⟨N2, hN2⟩ := (Filter.tendsto_atTop_atTop.1 hu_top)
    (Nat.ceil (max 0 (B * 4 * (u 0 : ℝ) / C0)))
  refine ⟨max N1 N2, fun M hM => ?_⟩
  have hM1 : N1 ≤ M := le_trans (le_max_left _ _) hM
  have hM2 : N2 ≤ M := le_trans (le_max_right _ _) hM
  obtain ⟨hbrM, hcM⟩ := hN1 M hM1
  have hbM_pos : (0 : ℝ) < (b M : ℝ) := Nat.cast_pos.2 (hpos M)
  have htel := c3_telescoping_prod b u v hpos hlim hu hv hsum hlt hu_step 0 M (Nat.zero_le M)
  simp only [Finset.range_eq_Ico]
  have hg_ge1 : (1 : ℝ) ≤ ∏ k ∈ Finset.Ico 0 M,
      (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ) := by
    have hpos_nat : 0 < ∏ k ∈ Finset.Ico 0 M, Nat.gcd (u k * b k - v k) (v k * b k) :=
      Finset.prod_pos (fun k _ => Nat.gcd_pos_of_pos_right _ (Nat.mul_pos (hv k) (hpos k)))
    rw [← Nat.cast_prod]
    exact_mod_cast hpos_nat
  have huM_ge : (u M : ℝ) / (u 0 : ℝ) ≤
      ((u M : ℝ) / (u 0 : ℝ)) *
        (∏ k ∈ Finset.Ico 0 M, (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ)) := by
    have : 0 ≤ (u M : ℝ) / (u 0 : ℝ) := by positivity
    nlinarith
  have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.Ico 0 M, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k)) :=
    Finset.prod_nonneg (fun k _ => by positivity)
  have hpref_le : (((b M : ℝ) * ((u M : ℝ) / (v M : ℝ))) /
      ((b 0 : ℝ) * ((u 0 : ℝ) / (v 0 : ℝ)))) *
      (((b 0 : ℝ) / ((2 : ℝ) ^ (2 ^ 0))) / ((b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)))) ≤ 4 / C0 := by
    have hden_pos : 0 < (b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)) := by positivity
    have hbr0_pos : 0 < (b 0 : ℝ) * ((u 0 : ℝ) / (v 0 : ℝ)) := by positivity
    have hc0_pos : 0 < (b 0 : ℝ) / ((2 : ℝ) ^ (2 ^ 0)) := by positivity
    have h1 : (((b M : ℝ) * ((u M : ℝ) / (v M : ℝ))) /
        ((b 0 : ℝ) * ((u 0 : ℝ) / (v 0 : ℝ)))) *
        (((b 0 : ℝ) / ((2 : ℝ) ^ (2 ^ 0))) / ((b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)))) =
        (((b M : ℝ) * ((u M : ℝ) / (v M : ℝ))) / ((b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)))) / C0 := by
      dsimp only [C0]
      field_simp
    rw [h1]
    have h2 : ((b M : ℝ) * ((u M : ℝ) / (v M : ℝ))) / ((b M : ℝ) / ((2 : ℝ) ^ (2 ^ M))) ≤ 4 := by
      rw [div_le_iff₀ hden_pos]
      linarith
    exact div_le_div_of_nonneg_right h2 (le_of_lt hC0_pos)
  have huM_bound : B * 4 * (u 0 : ℝ) / C0 ≤ (u M : ℝ) := by
    have h1 : (Nat.ceil (max 0 (B * 4 * (u 0 : ℝ) / C0)) : ℝ) ≤ (u M : ℝ) :=
      Nat.cast_le.2 (hN2 M hM2)
    exact le_trans (le_trans (le_max_right _ _) (Nat.le_ceil _)) h1
  have hfinal : B * (4 / C0) ≤ (4 / C0) * (∏ k ∈ Finset.Ico 0 M, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) := by
    calc B * (4 / C0) = (B * 4 * (u 0 : ℝ) / C0) / (u 0 : ℝ) := by field_simp
      _ ≤ (u M : ℝ) / (u 0 : ℝ) := div_le_div_of_nonneg_right huM_bound (le_of_lt hu0_pos)
      _ ≤ (((b M : ℝ) * ((u M : ℝ) / (v M : ℝ))) / ((b 0 : ℝ) * ((u 0 : ℝ) / (v 0 : ℝ)))) *
            (((b 0 : ℝ) / ((2 : ℝ) ^ (2 ^ 0))) / ((b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)))) *
            (∏ k ∈ Finset.Ico 0 M, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) := by
            rw [← htel]
            exact huM_ge
      _ ≤ (4 / C0) * (∏ k ∈ Finset.Ico 0 M, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) := by
            exact mul_le_mul_of_nonneg_right hpref_le hprod_nonneg
  have h4C0_pos : (0 : ℝ) < 4 / C0 := by positivity
  nlinarith

private lemma c3_subexp_u_mul_prod_g (b u v : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ M in Filter.atTop,
      (u M : ℝ) * (∏ k ∈ Finset.range M, (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ)) ≤
        (1 + ε) ^ M := by
  have hrat := c3_reduced_ratio_tendsto_one b u v hpos hlim hu hv hsum hlt
  have h_br_le : ∀ᶠ M in Filter.atTop, (b M : ℝ) * ((u M : ℝ) / (v M : ℝ)) ≤ 2 := by
    have h_ev : ∀ᶠ M in Filter.atTop,
        |((u M * b M - v M : ℕ) : ℝ) / (u M : ℝ) - 1| < (1 / 2 : ℝ) := by
      have hm := (Metric.tendsto_atTop.1 hrat) (1 / 2 : ℝ) (by norm_num)
      filter_upwards [Filter.eventually_atTop.2 hm] with M hM
      simpa only [Real.dist_eq] using hM
    have hb_ge3 : ∀ᶠ M in Filter.atTop, (3 : ℝ) ≤ (b M : ℝ) := by
      have h1 : ∀ᶠ M in Filter.atTop, (1 / 2 : ℝ) ≤ (b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)) := by
        have hm := (Metric.tendsto_atTop.1 hlim) (1 / 2 : ℝ) (by norm_num)
        filter_upwards [Filter.eventually_atTop.2 hm] with M hM
        rw [Real.dist_eq, abs_lt] at hM
        linarith
      filter_upwards [h1, Filter.eventually_ge_atTop 3] with M hM hM3
      rw [le_div_iff₀ (by positivity)] at hM
      have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (2 ^ M) := by
        have h2m : 3 ≤ 2 ^ M := by
          calc 3 ≤ 2 ^ 3 := by norm_num
            _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hM3
        calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          _ ≤ (2 : ℝ) ^ (2 ^ M) := pow_le_pow_right₀ (by norm_num) h2m
      linarith
    filter_upwards [h_ev, hb_ge3] with M hM hbM
    rw [abs_lt] at hM
    have hsub : ((u M * b M - v M : ℕ) : ℝ) / (u M : ℝ) = (b M : ℝ) - (v M : ℝ) / (u M : ℝ) := by
      rw [Nat.cast_sub (le_of_lt (hlt M)), Nat.cast_mul]
      have hum : (u M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hu M).ne'
      field_simp
    have hvu : (b M : ℝ) - 3 / 2 < (v M : ℝ) / (u M : ℝ) := by linarith
    have hbm_le : (b M : ℝ) ≤ 2 * ((v M : ℝ) / (u M : ℝ)) := by linarith
    have huM_pos : (0 : ℝ) < (u M : ℝ) := Nat.cast_pos.2 (hu M)
    have hvM_pos : (0 : ℝ) < (v M : ℝ) := Nat.cast_pos.2 (hv M)
    rw [mul_div_assoc', div_le_iff₀ hvM_pos]
    have h1 := mul_le_mul_of_nonneg_right hbm_le (le_of_lt huM_pos)
    have h2 : 2 * ((v M : ℝ) / (u M : ℝ)) * (u M : ℝ) = 2 * (v M : ℝ) := by field_simp
    linarith
  have hc_bounds : ∀ᶠ k in Filter.atTop,
      (1 / 2 : ℝ) ≤ (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k)) ∧
      (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k)) ≤ 1 + ε / 2 := by
    have hm := (Metric.tendsto_atTop.1 hlim) (min (1 / 2) (ε / 2)) (by positivity)
    filter_upwards [Filter.eventually_atTop.2 hm] with k hk
    rw [Real.dist_eq, abs_lt] at hk
    constructor
    · linarith [min_le_left (1 / 2 : ℝ) (ε / 2)]
    · linarith [min_le_right (1 / 2 : ℝ) (ε / 2)]
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (h_br_le.and hc_bounds)
  have hu0_pos : (0 : ℝ) < (u 0 : ℝ) := Nat.cast_pos.2 (hu 0)
  have hv0_pos : (0 : ℝ) < (v 0 : ℝ) := Nat.cast_pos.2 (hv 0)
  have hb0_pos : (0 : ℝ) < (b 0 : ℝ) := Nat.cast_pos.2 (hpos 0)
  let C0 : ℝ := ((b 0 : ℝ) * ((u 0 : ℝ) / (v 0 : ℝ))) / ((b 0 : ℝ) / ((2 : ℝ) ^ (2 ^ 0)))
  have hC0_pos : 0 < C0 := by dsimp only [C0]; positivity
  let P0 : ℝ := ∏ k ∈ Finset.range N0, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))
  have hP0_nonneg : 0 ≤ P0 := Finset.prod_nonneg (fun k _ => by positivity)
  let Kconst : ℝ := (u 0 : ℝ) * (4 / C0) * P0
  have hratio_lt : (1 + ε / 2) / (1 + ε) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hratio_nonneg : 0 ≤ (1 + ε / 2) / (1 + ε) := by positivity
  have htend_zero : Filter.Tendsto
      (fun M : ℕ => Kconst * (((1 + ε / 2) / (1 + ε)) ^ M)) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nonneg hratio_lt).const_mul Kconst
  have hev_le1 : ∀ᶠ M in Filter.atTop, Kconst * (((1 + ε / 2) / (1 + ε)) ^ M) ≤ 1 := by
    have hm := (Metric.tendsto_atTop.1 htend_zero) 1 one_pos
    filter_upwards [Filter.eventually_atTop.2 hm] with M hM
    rw [Real.dist_eq, sub_zero, abs_lt] at hM
    linarith
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 hev_le1
  refine Filter.eventually_atTop.2 ⟨max N0 N1, fun M hM => ?_⟩
  have hM0 : N0 ≤ M := le_trans (le_max_left _ _) hM
  have hM1 : N1 ≤ M := le_trans (le_max_right _ _) hM
  obtain ⟨hbrM, hcM_lo, _⟩ := hN0 M hM0
  have htel := c3_telescoping_prod b u v hpos hlim hu hv hsum hlt hu_step 0 M (Nat.zero_le M)
  simp only [Finset.range_eq_Ico]
  have hpref_le : (((b M : ℝ) * ((u M : ℝ) / (v M : ℝ))) /
      ((b 0 : ℝ) * ((u 0 : ℝ) / (v 0 : ℝ)))) *
      (((b 0 : ℝ) / ((2 : ℝ) ^ (2 ^ 0))) / ((b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)))) ≤ 4 / C0 := by
    have hden_pos : 0 < (b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)) := by positivity
    have hbr0_pos : 0 < (b 0 : ℝ) * ((u 0 : ℝ) / (v 0 : ℝ)) := by positivity
    have hc0_pos : 0 < (b 0 : ℝ) / ((2 : ℝ) ^ (2 ^ 0)) := by positivity
    have h1 : (((b M : ℝ) * ((u M : ℝ) / (v M : ℝ))) /
        ((b 0 : ℝ) * ((u 0 : ℝ) / (v 0 : ℝ)))) *
        (((b 0 : ℝ) / ((2 : ℝ) ^ (2 ^ 0))) / ((b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)))) =
        (((b M : ℝ) * ((u M : ℝ) / (v M : ℝ))) / ((b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)))) / C0 := by
      dsimp only [C0]
      field_simp
    rw [h1]
    have h2 : ((b M : ℝ) * ((u M : ℝ) / (v M : ℝ))) / ((b M : ℝ) / ((2 : ℝ) ^ (2 ^ M))) ≤ 4 := by
      rw [div_le_iff₀ hden_pos]
      linarith
    exact div_le_div_of_nonneg_right h2 (le_of_lt hC0_pos)
  have htail_le : ∀ m, N0 ≤ m →
      (∏ k ∈ Finset.Ico N0 m, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) ≤ (1 + ε / 2) ^ (m - N0) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.prod_Ico_succ_top hm]
      have hsub : m + 1 - N0 = (m - N0) + 1 := by omega
      rw [hsub, pow_succ]
      have hstep := (hN0 m hm).2.2
      have hnn1 : 0 ≤ ∏ k ∈ Finset.Ico N0 m, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k)) :=
        Finset.prod_nonneg (fun k _ => by positivity)
      have hnn2 : 0 ≤ (1 + ε / 2) ^ (m - N0) := by positivity
      exact mul_le_mul ih hstep (by positivity) hnn2
  have hprod_split : (∏ k ∈ Finset.Ico 0 M, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) ≤
      P0 * (1 + ε / 2) ^ M := by
    rw [← Finset.prod_Ico_consecutive _ (Nat.zero_le N0) hM0]
    have htail := htail_le M hM0
    have hpow_le : (1 + ε / 2) ^ (M - N0) ≤ (1 + ε / 2) ^ M :=
      pow_le_pow_right₀ (by linarith) (Nat.sub_le M N0)
    have hP0_eq : (∏ k ∈ Finset.Ico 0 N0, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) = P0 := by
      dsimp only [P0]
      rw [Finset.range_eq_Ico]
    rw [hP0_eq]
    exact mul_le_mul_of_nonneg_left (le_trans htail hpow_le) hP0_nonneg
  have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.Ico 0 M, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k)) :=
    Finset.prod_nonneg (fun k _ => by positivity)
  have hmul_eq : (u M : ℝ) * (∏ k ∈ Finset.Ico 0 M, (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ)) =
      (u 0 : ℝ) * (((u M : ℝ) / (u 0 : ℝ)) *
        (∏ k ∈ Finset.Ico 0 M, (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ))) := by
    field_simp
  have hbound1 : (u M : ℝ) * (∏ k ∈ Finset.Ico 0 M, (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ)) ≤
      Kconst * (1 + ε / 2) ^ M := by
    rw [hmul_eq, htel]
    have h1 : (((b M : ℝ) * ((u M : ℝ) / (v M : ℝ))) / ((b 0 : ℝ) * ((u 0 : ℝ) / (v 0 : ℝ)))) *
        (((b 0 : ℝ) / ((2 : ℝ) ^ (2 ^ 0))) / ((b M : ℝ) / ((2 : ℝ) ^ (2 ^ M)))) *
        (∏ k ∈ Finset.Ico 0 M, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) ≤
        (4 / C0) * (P0 * (1 + ε / 2) ^ M) := by
      calc _ ≤ (4 / C0) * (∏ k ∈ Finset.Ico 0 M, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) :=
            mul_le_mul_of_nonneg_right hpref_le hprod_nonneg
        _ ≤ (4 / C0) * (P0 * (1 + ε / 2) ^ M) :=
            mul_le_mul_of_nonneg_left hprod_split (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hu0_pos)
    dsimp only [Kconst]
    linarith
  have hbound2 : Kconst * (1 + ε / 2) ^ M ≤ (1 + ε) ^ M := by
    have h1 := hN1 M hM1
    have hpow_pos : (0 : ℝ) < (1 + ε) ^ M := by positivity
    rw [div_pow] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hpow_pos)
    have hpow_ne : (1 + ε) ^ M ≠ 0 := hpow_pos.ne'
    have h3 : Kconst * ((1 + ε / 2) ^ M / (1 + ε) ^ M) * (1 + ε) ^ M =
        Kconst * (1 + ε / 2) ^ M := by
      field_simp
    linarith
  exact le_trans hbound1 hbound2

private lemma c4_reduced_step_of_hsum (b u v : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n) (hcop : ∀ n, Nat.Coprime (u n) (v n))
    (hsum : ∀ n, (u n : ℝ) / (v n : ℝ) = ∑' k, (1 : ℝ) / (b (n + k) : ℝ)) :
    (∀ n, v n < u n * b n) ∧
    (∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n)) ∧
    (∀ n, v (n + 1) = (v n * b n) / Nat.gcd (u n * b n - v n) (v n * b n)) := by
  have hsumm : Summable (fun n => (1 : ℝ) / (b n : ℝ)) := c2_summable_inv b hpos hlim
  have htail_eq : ∀ n, (u n : ℝ) / (v n : ℝ) =
      (1 : ℝ) / (b n : ℝ) + (u (n + 1) : ℝ) / (v (n + 1) : ℝ) := by
    intro n
    rw [hsum n, hsum (n + 1)]
    have hsh : Summable (fun k => (1 : ℝ) / (b (n + k) : ℝ)) := by
      simpa [Nat.add_comm] using (summable_nat_add_iff n).2 hsumm
    rw [hsh.tsum_eq_zero_add]
    simp only [Nat.add_zero]
    congr 1
    apply tsum_congr
    intro k
    have hk : n + (k + 1) = (n + 1) + k := by omega
    rw [hk]
  have hlt : ∀ n, v n < u n * b n := by
    intro n
    have hbn : (0 : ℝ) < (b n : ℝ) := Nat.cast_pos.2 (hpos n)
    have hvn : (0 : ℝ) < (v n : ℝ) := Nat.cast_pos.2 (hv n)
    have hnext_pos : (0 : ℝ) < (u (n + 1) : ℝ) / (v (n + 1) : ℝ) :=
      div_pos (Nat.cast_pos.2 (hu (n + 1))) (Nat.cast_pos.2 (hv (n + 1)))
    have hgt : (1 : ℝ) / (b n : ℝ) < (u n : ℝ) / (v n : ℝ) := by
      linarith [htail_eq n]
    have hmul : (v n : ℝ) < (u n : ℝ) * (b n : ℝ) := by
      have h1 := (div_lt_div_iff₀ hbn hvn).1 hgt
      linarith
    exact_mod_cast hmul
  have hrat_eq : ∀ n, u (n + 1) * (v n * b n) = v (n + 1) * (u n * b n - v n) := by
    intro n
    have hbn : (b n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.2 (hpos n))
    have hvn : (v n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.2 (hv n))
    have hvn1 : (v (n + 1) : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.2 (hv (n + 1)))
    have heq : (u (n + 1) : ℝ) / (v (n + 1) : ℝ) =
        ((u n * b n - v n : ℕ) : ℝ) / ((v n * b n : ℕ) : ℝ) := by
      have h1 : (u (n + 1) : ℝ) / (v (n + 1) : ℝ) =
          (u n : ℝ) / (v n : ℝ) - (1 : ℝ) / (b n : ℝ) := by linarith [htail_eq n]
      rw [h1, Nat.cast_sub (le_of_lt (hlt n)), Nat.cast_mul, Nat.cast_mul]
      field_simp [hbn, hvn]
    have hcross : (u (n + 1) : ℝ) * ((v n * b n : ℕ) : ℝ) =
        (v (n + 1) : ℝ) * ((u n * b n - v n : ℕ) : ℝ) := by
      have hden : ((v n * b n : ℕ) : ℝ) ≠ 0 := by
        rw [Nat.cast_mul]; exact mul_ne_zero hvn hbn
      rw [mul_comm (v (n + 1) : ℝ)]
      exact (div_eq_div_iff hvn1 hden).1 heq
    exact_mod_cast hcross
  have hsteps : ∀ n,
      u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n) ∧
      v (n + 1) = (v n * b n) / Nat.gcd (u n * b n - v n) (v n * b n) := by
    intro n
    set A := u n * b n - v n
    set B := v n * b n
    set g := Nat.gcd A B
    have hA_pos : 0 < A := Nat.sub_pos_of_lt (hlt n)
    have hB_pos : 0 < B := Nat.mul_pos (hv n) (hpos n)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left B hA_pos
    have hcop_AB : Nat.Coprime (A / g) (B / g) := Nat.coprime_div_gcd_div_gcd hg_pos
    have hmul_div : u (n + 1) * (B / g) = v (n + 1) * (A / g) := by
      have h1 : g * (u (n + 1) * (B / g)) = g * (v (n + 1) * (A / g)) := by
        calc g * (u (n + 1) * (B / g))
            = u (n + 1) * (g * (B / g)) := by ring
          _ = u (n + 1) * B := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)]
          _ = v (n + 1) * A := hrat_eq n
          _ = v (n + 1) * (g * (A / g)) := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)]
          _ = g * (v (n + 1) * (A / g)) := by ring
      exact Nat.eq_of_mul_eq_mul_left hg_pos h1
    have hu_dvd : u (n + 1) ∣ A / g :=
      (hcop (n + 1)).dvd_of_dvd_mul_left ⟨B / g, hmul_div.symm⟩
    have hA_dvd : A / g ∣ u (n + 1) :=
      hcop_AB.dvd_of_dvd_mul_right ⟨v (n + 1), by linarith [hmul_div]⟩
    have hu_eq : u (n + 1) = A / g := Nat.dvd_antisymm hu_dvd hA_dvd
    have hv_eq : v (n + 1) = B / g := by
      have h2 : (A / g) * (B / g) = (A / g) * v (n + 1) := by
        calc (A / g) * (B / g) = u (n + 1) * (B / g) := by rw [hu_eq]
          _ = v (n + 1) * (A / g) := hmul_div
          _ = (A / g) * v (n + 1) := by ring
      have hAg_pos : 0 < A / g := hu_eq ▸ hu (n + 1)
      exact (Nat.eq_of_mul_eq_mul_left hAg_pos h2).symm
    exact ⟨hu_eq, hv_eq⟩
  exact ⟨hlt, fun n => (hsteps n).1, fun n => (hsteps n).2⟩

private lemma c4_prod_deviation_tendsto_atTop (b u v : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n) (hcop : ∀ n, Nat.Coprime (u n) (v n))
    (hsum : ∀ n, (u n : ℝ) / (v n : ℝ) = ∑' k, (1 : ℝ) / (b (n + k) : ℝ)) :
    Filter.Tendsto (fun n => ∏ k ∈ Finset.range n, ((b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))))
      Filter.atTop Filter.atTop := by
  have ⟨hlt, hu_step, hv_step⟩ := c4_reduced_step_of_hsum b u v hpos hlim hu hv hcop hsum
  exact c3_prod_ratio_tendsto_atTop b u v hpos hlim hu hv hcop
    (fun n => (hsum n).symm) hlt hu_step hv_step

private lemma c4_irrational_of_not_tendsto_prod_deviation (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hbd : ¬ Filter.Tendsto (fun n => ∏ k ∈ Finset.range n, ((b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))))
      Filter.atTop Filter.atTop) :
    Irrational (∑' n, (1 : ℝ) / (b n : ℝ)) := by
  intro ⟨q, hq⟩
  have hsumm : Summable (fun n => (1 : ℝ) / (b n : ℝ)) := c2_summable_inv b hpos hlim
  obtain ⟨u, v, hu, hv, hcop, hsum, _hlt, _hu_step, _hv_step⟩ :=
    c2_reduced_tail_exists b hpos hsumm q hq.symm
  exact hbd (c4_prod_deviation_tendsto_atTop b u v hpos hlim hu hv hcop (fun n => (hsum n).symm))

private def c5_P (b u v : ℕ → ℕ) (n : ℕ) : ℕ :=
  u n * ∏ k ∈ Finset.range n, Nat.gcd (u k * b k - v k) (v k * b k)

private lemma c5_P_pos (b u v : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n) (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n) (n : ℕ) :
    0 < c5_P b u v n := by
  dsimp only [c5_P]
  apply Nat.mul_pos (hu n)
  apply Finset.prod_pos
  intro k _
  exact Nat.gcd_pos_of_pos_right _ (Nat.mul_pos (hv k) (hpos k))

private lemma c5_P_second_order_rec (b u v : ℕ → ℕ)
    (_hpos : ∀ n, 0 < b n) (_hu : ∀ n, 0 < u n) (_hv : ∀ n, 0 < v n)
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = v n * b n / Nat.gcd (u n * b n - v n) (v n * b n))
    (n : ℕ) :
    c5_P b u v (n + 2) + b n ^ 2 * c5_P b u v n =
      (b (n + 1) + b n) * c5_P b u v (n + 1) := by
  let g : ℕ → ℕ := fun k => Nat.gcd (u k * b k - v k) (v k * b k)
  let G : ℕ → ℕ := fun m => ∏ k ∈ Finset.range m, g k
  have hP_step : ∀ m, c5_P b u v (m + 1) + v m * G m = b m * c5_P b u v m := by
    intro m
    have hG : G (m + 1) = G m * g m := Finset.prod_range_succ g m
    have hP1 : c5_P b u v (m + 1) = (u m * b m - v m) * G m := by
      dsimp only [c5_P, G, g] at hG ⊢
      rw [hG, hu_step m]
      have hdvd : g m ∣ u m * b m - v m := Nat.gcd_dvd_left _ _
      calc
        ((u m * b m - v m) / g m) * (G m * g m)
            = ((u m * b m - v m) / g m * g m) * G m := by ring
        _ = (u m * b m - v m) * G m := by rw [Nat.div_mul_cancel hdvd]
    rw [hP1]
    have hle : v m ≤ u m * b m := le_of_lt (hlt m)
    have hsub : (u m * b m - v m) * G m + v m * G m = (u m * b m) * G m := by
      rw [← add_mul, Nat.sub_add_cancel hle]
    rw [hsub]
    dsimp only [c5_P, G, g]
    ring
  have hQ_step : ∀ m, v (m + 1) * G (m + 1) = b m * (v m * G m) := by
    intro m
    have hG : G (m + 1) = G m * g m := Finset.prod_range_succ g m
    rw [hG, hv_step m]
    have hdvd : g m ∣ v m * b m := Nat.gcd_dvd_right _ _
    calc
      (v m * b m / g m) * (G m * g m)
          = (v m * b m / g m * g m) * G m := by ring
      _ = (v m * b m) * G m := by rw [Nat.div_mul_cancel hdvd]
      _ = b m * (v m * G m) := by ring
  have hP1 := hP_step n
  have hP2 := hP_step (n + 1)
  rw [hQ_step n] at hP2
  have hcancel :
      c5_P b u v (n + 2) + b n ^ 2 * c5_P b u v n + b n * (v n * G n) =
      (b (n + 1) + b n) * c5_P b u v (n + 1) + b n * (v n * G n) := by
    calc
      c5_P b u v (n + 2) + b n ^ 2 * c5_P b u v n + b n * (v n * G n)
          = (c5_P b u v (n + 2) + b n * (v n * G n)) + b n * (b n * c5_P b u v n) := by ring
      _ = b (n + 1) * c5_P b u v (n + 1) + b n * (c5_P b u v (n + 1) + v n * G n) := by
            rw [hP2, ← hP1]
      _ = (b (n + 1) + b n) * c5_P b u v (n + 1) + b n * (v n * G n) := by ring
  exact Nat.add_right_cancel hcancel

private lemma c5_P_ratio_tendsto_one (b u v : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = v n * b n / Nat.gcd (u n * b n - v n) (v n * b n)) :
    Filter.Tendsto (fun n => (c5_P b u v n : ℝ) / (c5_P b u v (n + 1) : ℝ))
      Filter.atTop (nhds 1) := by
  have hb_ratio : Filter.Tendsto (fun n => (b (n + 1) : ℝ) / ((b n : ℝ) ^ 2))
      Filter.atTop (nhds 1) := by
    have hnum : Filter.Tendsto (fun n => (b (n + 1) : ℝ) / ((2 : ℝ) ^ (2 ^ (n + 1))))
        Filter.atTop (nhds 1) :=
      hlim.comp (Filter.tendsto_add_atTop_nat 1)
    have hden : Filter.Tendsto (fun n => ((b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) ^ 2)
        Filter.atTop (nhds (1 ^ 2)) :=
      hlim.pow 2
    have hdiv := hnum.div hden (by norm_num)
    have h1 : (1 : ℝ) / 1 ^ 2 = 1 := by norm_num
    rw [h1] at hdiv
    refine hdiv.congr fun n => ?_
    dsimp only [Pi.div_apply]
    have hpow : (2 : ℝ) ^ (2 ^ (n + 1)) = ((2 : ℝ) ^ (2 ^ n)) ^ 2 := by
      rw [← pow_mul, pow_succ]
    have h2ne : (2 : ℝ) ^ (2 ^ n) ≠ 0 := by positivity
    have hbne : (b n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hpos n))
    rw [hpow]
    field_simp [h2ne, hbne]
  have hb_inv : Filter.Tendsto (fun n => (1 : ℝ) / (b n : ℝ)) Filter.atTop (nhds 0) := by
    have hb_ge : ∀ᶠ n in Filter.atTop, (1 : ℝ) / 2 * (2 : ℝ) ^ (2 ^ n) ≤ (b n : ℝ) := by
      have hhalf : ∀ᶠ n in Filter.atTop, (1 : ℝ) / 2 ≤ (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n)) :=
        hlim.eventually (Ici_mem_nhds (by norm_num))
      refine hhalf.mono fun n hn => (le_div_iff₀ (by positivity)).mp hn
    have hhalf_pow : Filter.Tendsto (fun n => (2 : ℝ) * ((1 : ℝ) / 2) ^ n)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 : ℝ) / 2 < 1)).const_mul 2
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity) ?_ hhalf_pow
    refine hb_ge.mono fun n hn => ?_
    have h2n_le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 ^ n) :=
      pow_le_pow_right₀ (by norm_num) (le_of_lt (Nat.lt_two_pow_self))
    have hbn_pos : (0 : ℝ) < (b n : ℝ) := Nat.cast_pos.mpr (hpos n)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ hbn_pos hpow_pos]
    linarith
  have herr2 : Filter.Tendsto
      (fun n => (c5_P b u v (n + 2) : ℝ) / ((b n : ℝ) ^ 2 * (c5_P b u v (n + 1) : ℝ)))
      Filter.atTop (nhds 0) := by
    have hsub := c3_subexp_u_mul_prod_g b u v hpos hlim hu hv hsum hlt hu_step 1 one_pos
    have hP2_le : ∀ᶠ n in Filter.atTop, (c5_P b u v (n + 2) : ℝ) ≤ (2 : ℝ) ^ (n + 2) := by
      refine ((Filter.tendsto_add_atTop_nat 2).eventually hsub).mono fun n hn => ?_
      have hcast : (c5_P b u v (n + 2) : ℝ) =
          (u (n + 2) : ℝ) *
            ∏ k ∈ Finset.range (n + 2), (Nat.gcd (u k * b k - v k) (v k * b k) : ℝ) := by
        dsimp only [c5_P]; push_cast; rfl
      rw [hcast]
      have h11 : (1 + 1 : ℝ) = 2 := by norm_num
      rw [h11] at hn
      exact hn
    have hb_ge : ∀ᶠ n in Filter.atTop, (1 : ℝ) / 2 * (2 : ℝ) ^ (2 ^ n) ≤ (b n : ℝ) := by
      have hhalf : ∀ᶠ n in Filter.atTop, (1 : ℝ) / 2 ≤ (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n)) :=
        hlim.eventually (Ici_mem_nhds (by norm_num))
      refine hhalf.mono fun n hn => (le_div_iff₀ (by positivity)).mp hn
    have hge4 : ∀ᶠ n in Filter.atTop, 4 ≤ n := Filter.eventually_ge_atTop 4
    have hexp : ∀ m, 4 ≤ m → 2 * m + 4 ≤ 2 ^ (m + 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        rw [pow_succ]
        omega
    have hdom : Filter.Tendsto (fun n => (1 : ℝ) / (2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
      simpa [one_div_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
    refine squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity) ?_ hdom
    filter_upwards [hP2_le, hb_ge, hge4] with n hP2 hb hn4
    have hP1_ge1 : (1 : ℝ) ≤ (c5_P b u v (n + 1) : ℝ) := by
      exact_mod_cast c5_P_pos b u v hpos hu hv (n + 1)
    have hbn_pos : (0 : ℝ) < (b n : ℝ) := Nat.cast_pos.mpr (hpos n)
    have hP1_pos : (0 : ℝ) < (c5_P b u v (n + 1) : ℝ) := by linarith
    have hbsq_ge : (1 : ℝ) / 4 * (2 : ℝ) ^ (2 ^ (n + 1)) ≤ (b n : ℝ) ^ 2 := by
      have hpow : (2 : ℝ) ^ (2 ^ (n + 1)) = ((2 : ℝ) ^ (2 ^ n)) ^ 2 := by
        rw [← pow_mul, pow_succ]
      have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (2 ^ n) := by positivity
      rw [hpow]
      nlinarith
    have hpow_ge : (2 : ℝ) ^ (2 * n + 4) ≤ (2 : ℝ) ^ (2 ^ (n + 1)) :=
      pow_le_pow_right₀ (by norm_num) (hexp n hn4)
    have hmul_ge : (2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ n ≤ (b n : ℝ) ^ 2 := by
      have h1 : (2 : ℝ) ^ (2 * n + 4) = 4 * ((2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ n) := by
        have ha : (2 : ℝ) ^ (2 * n + 4) = (2 : ℝ) ^ 2 * (2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ n := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
        rw [ha]
        ring
      linarith
    have hden_ge : (2 : ℝ) ^ (n + 2) * (2 : ℝ) ^ n ≤ (b n : ℝ) ^ 2 * (c5_P b u v (n + 1) : ℝ) := by
      nlinarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h2n_pos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    nlinarith
  have hsum_lim : Filter.Tendsto
      (fun n => (b (n + 1) : ℝ) / ((b n : ℝ) ^ 2) + (1 : ℝ) / (b n : ℝ) -
        (c5_P b u v (n + 2) : ℝ) / ((b n : ℝ) ^ 2 * (c5_P b u v (n + 1) : ℝ)))
      Filter.atTop (nhds (1 + 0 - 0)) :=
    (hb_ratio.add hb_inv).sub herr2
  have h100 : (1 : ℝ) + 0 - 0 = 1 := by norm_num
  rw [h100] at hsum_lim
  refine hsum_lim.congr fun n => ?_
  have hrec_nat := c5_P_second_order_rec b u v hpos hu hv hlt hu_step hv_step n
  have hrec : (c5_P b u v (n + 2) : ℝ) + (b n : ℝ) ^ 2 * (c5_P b u v n : ℝ) =
      ((b (n + 1) : ℝ) + (b n : ℝ)) * (c5_P b u v (n + 1) : ℝ) := by
    exact_mod_cast hrec_nat
  have hbn_ne : (b n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hpos n))
  have hP1_ne : (c5_P b u v (n + 1) : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr (c5_P_pos b u v hpos hu hv (n + 1)))
  field_simp [hbn_ne, hP1_ne]
  linarith

private lemma c5_irrational_of_eventually_le_two_pow (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / ((2 : ℝ) ^ (2 ^ n))) Filter.atTop (nhds 1))
    (hle : ∀ᶠ n in Filter.atTop, b n ≤ 2 ^ 2 ^ n) :
    Irrational (∑' n, (1 : ℝ) / (b n : ℝ)) := by
  apply c4_irrational_of_not_tendsto_prod_deviation b hpos hlim
  intro htend
  rw [Filter.eventually_atTop] at hle
  obtain ⟨N, hN⟩ := hle
  set M : ℝ := ∏ k ∈ Finset.range N, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))
  have hbound : ∀ n, N ≤ n →
      (∏ k ∈ Finset.range n, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k))) ≤ M := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_refl M
    | succ k hk ih =>
      rw [Finset.prod_range_succ]
      have hratio_le : (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k)) ≤ 1 := by
        have hcast : (b k : ℝ) ≤ (2 : ℝ) ^ (2 ^ k) := by exact_mod_cast hN k hk
        exact (div_le_one (by positivity)).mpr hcast
      have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.range k, (b j : ℝ) / ((2 : ℝ) ^ (2 ^ j)) :=
        Finset.prod_nonneg fun j _ => div_nonneg (Nat.cast_nonneg _) (by positivity)
      calc
        (∏ j ∈ Finset.range k, (b j : ℝ) / ((2 : ℝ) ^ (2 ^ j))) *
            ((b k : ℝ) / ((2 : ℝ) ^ (2 ^ k)))
            ≤ (∏ j ∈ Finset.range k, (b j : ℝ) / ((2 : ℝ) ^ (2 ^ j))) * 1 :=
              mul_le_mul_of_nonneg_left hratio_le hprod_nonneg
        _ = ∏ j ∈ Finset.range k, (b j : ℝ) / ((2 : ℝ) ^ (2 ^ j)) := mul_one _
        _ ≤ M := ih
  have hgt : ∀ᶠ n in Filter.atTop, M + 1 ≤ ∏ k ∈ Finset.range n, (b k : ℝ) / ((2 : ℝ) ^ (2 ^ k)) :=
    htend.eventually (Filter.eventually_ge_atTop (M + 1))
  obtain ⟨n, hnN, hnM⟩ := ((Filter.eventually_ge_atTop N).and hgt).exists
  linarith [hbound n hnN]

private lemma c17_P_le_const_mul_prod_beta (b u v : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = v n * b n / Nat.gcd (u n * b n - v n) (v n * b n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in Filter.atTop,
      (c5_P b u v n : ℝ) ≤ C * ∏ k ∈ Finset.range n, (b k : ℝ) / (2 : ℝ) ^ (2 ^ k) := by
  let P : ℕ → ℕ := c5_P b u v
  let β : ℕ → ℝ := fun k => (b k : ℝ) / (2 : ℝ) ^ (2 ^ k)
  have hP_pos : ∀ k, (0 : ℝ) < (P k : ℝ) := fun k =>
    Nat.cast_pos.mpr (c5_P_pos b u v hpos hu hv k)
  have hβ_pos : ∀ k, 0 < β k := fun k => by
    dsimp only [β]
    exact div_pos (Nat.cast_pos.mpr (hpos k)) (by positivity)
  have hPratio := c5_P_ratio_tendsto_one b u v hpos hlim hu hv hsum hlt hu_step hv_step
  have hβ_ev : ∀ᶠ k in Filter.atTop, (1 / 2 : ℝ) < β k :=
    hlim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hP_ev : ∀ᶠ k in Filter.atTop, (1 / 2 : ℝ) < (P k : ℝ) / (P (k + 1) : ℝ) :=
    hPratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  rcases Filter.eventually_atTop.mp hβ_ev with ⟨N1, hN1⟩
  rcases Filter.eventually_atTop.mp hP_ev with ⟨N2, hN2⟩
  let N0 : ℕ := max (max N1 N2) 2
  have hstep : ∀ k, N0 ≤ k → β (k + 1) * (P (k + 1) : ℝ) ≤ β k * (β k * (P k : ℝ)) := by
    intro k hk
    have hk1 : N1 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
    have hk2 : N2 ≤ k + 1 := by
      have : N2 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
      omega
    have hk_ge2 : 2 ≤ k := le_trans (le_max_right _ _) hk
    have hβ_lo : (1 / 2 : ℝ) < β k := hN1 k hk1
    have hP_lo : (1 / 2 : ℝ) < (P (k + 1) : ℝ) / (P (k + 2) : ℝ) := hN2 (k + 1) hk2
    have hP2_le : (P (k + 2) : ℝ) ≤ 2 * (P (k + 1) : ℝ) := by
      have hpos2 : (0 : ℝ) < (P (k + 2) : ℝ) := hP_pos (k + 2)
      have h1 : (1 / 2 : ℝ) * (P (k + 2) : ℝ) < (P (k + 1) : ℝ) := (lt_div_iff₀ hpos2).mp hP_lo
      linarith
    have h2pow : (16 : ℝ) ≤ (2 : ℝ) ^ (2 ^ k) := by
      have h4 : 4 ≤ 2 ^ k := by
        calc (4 : ℕ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_ge2
      calc (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
        _ ≤ (2 : ℝ) ^ (2 ^ k) := pow_le_pow_right₀ (by norm_num) h4
    have hbk_ge2 : (2 : ℝ) ≤ (b k : ℝ) := by
      have h1 : (1 / 2 : ℝ) * (2 : ℝ) ^ (2 ^ k) < (b k : ℝ) :=
        (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 ^ k))).mp hβ_lo
      linarith
    have hP2_le_bP1 : (P (k + 2) : ℝ) ≤ (b k : ℝ) * (P (k + 1) : ℝ) := by
      have h1 : 2 * (P (k + 1) : ℝ) ≤ (b k : ℝ) * (P (k + 1) : ℝ) :=
        mul_le_mul_of_nonneg_right hbk_ge2 (le_of_lt (hP_pos (k + 1)))
      linarith
    have hrecR : (P (k + 2) : ℝ) + (b k : ℝ) ^ 2 * (P k : ℝ) =
        ((b (k + 1) : ℝ) + (b k : ℝ)) * (P (k + 1) : ℝ) := by
      exact_mod_cast c5_P_second_order_rec b u v hpos hu hv hlt hu_step hv_step k
    have hcore : (b (k + 1) : ℝ) * (P (k + 1) : ℝ) ≤ (b k : ℝ) ^ 2 * (P k : ℝ) := by
      linarith
    have hpow_sq : (2 : ℝ) ^ (2 ^ (k + 1)) = ((2 : ℝ) ^ (2 ^ k)) ^ 2 := by
      rw [pow_succ, pow_mul]
    have hden_pos : (0 : ℝ) < ((2 : ℝ) ^ (2 ^ k)) ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right hcore (le_of_lt hden_pos)
    dsimp only [β]
    rw [hpow_sq]
    have hL : (b (k + 1) : ℝ) / ((2 : ℝ) ^ (2 ^ k)) ^ 2 * (P (k + 1) : ℝ) =
        ((b (k + 1) : ℝ) * (P (k + 1) : ℝ)) / ((2 : ℝ) ^ (2 ^ k)) ^ 2 := by ring
    have hR : (b k : ℝ) / (2 : ℝ) ^ (2 ^ k) * ((b k : ℝ) / (2 : ℝ) ^ (2 ^ k) * (P k : ℝ)) =
        ((b k : ℝ) ^ 2 * (P k : ℝ)) / ((2 : ℝ) ^ (2 ^ k)) ^ 2 := by ring
    rw [hL, hR]
    exact hdiv
  let prod0 : ℝ := ∏ k ∈ Finset.range N0, β k
  have hprod0_pos : 0 < prod0 := Finset.prod_pos (fun k _ => hβ_pos k)
  let A : ℝ := (β N0 * (P N0 : ℝ)) / prod0
  have hA_pos : 0 < A := div_pos (mul_pos (hβ_pos N0) (hP_pos N0)) hprod0_pos
  have hind : ∀ n, N0 ≤ n → β n * (P n : ℝ) ≤ A * ∏ k ∈ Finset.range n, β k := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      dsimp only [A, prod0]
      rw [div_mul_cancel₀ _ (ne_of_gt hprod0_pos)]
    | succ m hm ih =>
      have h1 := hstep m hm
      have h2 := mul_le_mul_of_nonneg_left ih (le_of_lt (hβ_pos m))
      rw [Finset.prod_range_succ]
      calc β (m + 1) * (P (m + 1) : ℝ)
          ≤ β m * (β m * (P m : ℝ)) := h1
        _ ≤ β m * (A * ∏ k ∈ Finset.range m, β k) := h2
        _ = A * ((∏ k ∈ Finset.range m, β k) * β m) := by ring
  refine ⟨2 * A, by linarith, Filter.eventually_atTop.mpr ⟨N0, ?_⟩⟩
  intro n hn
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hβn : (1 / 2 : ℝ) < β n := hN1 n hn1
  have h1 : (1 / 2 : ℝ) * (P n : ℝ) ≤ β n * (P n : ℝ) :=
    mul_le_mul_of_nonneg_right (le_of_lt hβn) (le_of_lt (hP_pos n))
  have h2 := hind n hn
  have h3 : (1 / 2 : ℝ) * (P n : ℝ) ≤ A * ∏ k ∈ Finset.range n, β k := le_trans h1 h2
  dsimp only [P, β] at h3
  linarith

private noncomputable def c21_X (b : ℕ → ℕ) (n : ℕ) : ℝ :=
  (∏ k ∈ Finset.range n, (b k : ℝ) / (2 : ℝ) ^ (2 ^ k)) /
    ((b n : ℝ) / (2 : ℝ) ^ (2 ^ n))

private lemma c21_X_pos (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n) (n : ℕ) :
    0 < c21_X b n := by
  unfold c21_X
  apply div_pos
  · apply Finset.prod_pos
    intro k _
    exact div_pos (Nat.cast_pos.mpr (hpos k)) (by positivity)
  · exact div_pos (Nat.cast_pos.mpr (hpos n)) (by positivity)

private lemma c21_X_succ_div_X (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n) (k : ℕ) :
    c21_X b (k + 1) / c21_X b k = (b k : ℝ) ^ 2 / (b (k + 1) : ℝ) := by
  unfold c21_X
  rw [Finset.prod_range_succ]
  have hbk : (b k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos k).ne'
  have hbk1 : (b (k + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos (k + 1)).ne'
  have hprod_ne : (∏ j ∈ Finset.range k, (b j : ℝ) / (2 : ℝ) ^ (2 ^ j)) ≠ 0 := by
    apply ne_of_gt
    apply Finset.prod_pos
    intro j _
    exact div_pos (Nat.cast_pos.mpr (hpos j)) (by positivity)
  have hpow : (2 : ℝ) ^ (2 ^ (k + 1)) = ((2 : ℝ) ^ (2 ^ k)) ^ 2 := by
    rw [pow_succ, mul_two, pow_add, sq]
  have h2k : (2 : ℝ) ^ (2 ^ k) ≠ 0 := by positivity
  rw [hpow]
  field_simp [hbk, hbk1, hprod_ne, h2k]

private lemma c22_P_le_r_pow (b u v : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = v n * b n / Nat.gcd (u n * b n - v n) (v n * b n))
    (r : ℝ) (hr : 1 < r) : ∀ᶠ m in Filter.atTop, (c5_P b u v m : ℝ) ≤ r ^ m := by
  obtain ⟨C, hCpos, hCev⟩ :=
    c17_P_le_const_mul_prod_beta b u v hpos hlim hu hv hsum hlt hu_step hv_step
  set s : ℝ := (1 + r) / 2
  have hs1 : 1 < s := by dsimp [s]; linarith
  have hsr : s < r := by dsimp [s]; linarith
  have hspos : 0 < s := by linarith
  have hrpos : 0 < r := by linarith
  have hev_s : ∀ᶠ k in Filter.atTop, (b k : ℝ) / (2 : ℝ) ^ (2 ^ k) ≤ s := by
    have hlt_ev : ∀ᶠ k in Filter.atTop, (b k : ℝ) / (2 : ℝ) ^ (2 ^ k) < s :=
      hlim.eventually (gt_mem_nhds hs1)
    exact hlt_ev.mono fun k hk => hk.le
  rw [Filter.eventually_atTop] at hev_s
  obtain ⟨N₁, hN₁⟩ := hev_s
  set B : ℝ := ∏ k ∈ Finset.range N₁, (b k : ℝ) / (2 : ℝ) ^ (2 ^ k)
  have hBpos : 0 < B :=
    Finset.prod_pos fun k _ => div_pos (Nat.cast_pos.mpr (hpos k)) (by positivity)
  have hprod_le : ∀ n, N₁ ≤ n →
      ∏ k ∈ Finset.range n, (b k : ℝ) / (2 : ℝ) ^ (2 ^ k) ≤ B * s ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have h1 : (1 : ℝ) ≤ s ^ N₁ := one_le_pow₀ hs1.le
      have h2 : B * 1 ≤ B * s ^ N₁ := mul_le_mul_of_nonneg_left h1 hBpos.le
      simpa [B] using h2
    | succ k hk ih =>
      rw [Finset.prod_range_succ, pow_succ]
      have hbk : (b k : ℝ) / (2 : ℝ) ^ (2 ^ k) ≤ s := hN₁ k hk
      have hmul : (∏ j ∈ Finset.range k, (b j : ℝ) / (2 : ℝ) ^ (2 ^ j)) *
          ((b k : ℝ) / (2 : ℝ) ^ (2 ^ k)) ≤ (B * s ^ k) * s :=
        mul_le_mul ih hbk (div_nonneg (Nat.cast_nonneg _) (by positivity)) (by positivity)
      linarith
  have hratio_lt : s / r < 1 := (div_lt_one hrpos).mpr hsr
  have hratio_nn : 0 ≤ s / r := div_nonneg hspos.le hrpos.le
  have htend : Filter.Tendsto (fun n : ℕ => (s / r) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt
  have hev_small : ∀ᶠ n in Filter.atTop, (s / r) ^ n < 1 / (C * B) :=
    htend.eventually (gt_mem_nhds (by positivity))
  have hev_ge : ∀ᶠ n in Filter.atTop, N₁ ≤ n := Filter.eventually_ge_atTop N₁
  filter_upwards [hCev, hev_ge, hev_small] with n hCn hnN₁ hsmall
  have h1 : (c5_P b u v n : ℝ) ≤ C * (B * s ^ n) :=
    le_trans hCn (mul_le_mul_of_nonneg_left (hprod_le n hnN₁) hCpos.le)
  have h2 : C * B * (s / r) ^ n ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hsmall.le (mul_pos hCpos hBpos).le
    have hcb : C * B ≠ 0 := ne_of_gt (mul_pos hCpos hBpos)
    have hrhs : C * B * (1 / (C * B)) = 1 := by field_simp
    linarith
  have h3 : (C * B * (s / r) ^ n) * r ^ n ≤ 1 * r ^ n :=
    mul_le_mul_of_nonneg_right h2 (pow_nonneg hrpos.le n)
  have h4 : (C * B * (s / r) ^ n) * r ^ n = C * (B * s ^ n) := by
    rw [div_pow]
    have hrn : r ^ n ≠ 0 := pow_ne_zero n (ne_of_gt hrpos)
    field_simp
  linarith

private lemma c25_not_eventually_sylvester (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    (N : ℕ) (hsyl : ∀ k, N ≤ k → b (k + 1) + b k = b k ^ 2 + 1) : False := by
  have hlim' := Metric.tendsto_atTop.mp hlim (1 / 8) (by norm_num)
  obtain ⟨N0, hN0⟩ := hlim'
  let N1 : ℕ := max (max N N0) 2
  have hN1_N : N ≤ N1 := le_trans (le_max_left N N0) (le_max_left _ 2)
  have hN1_N0 : N0 ≤ N1 := le_trans (le_max_right N N0) (le_max_left _ 2)
  have hN1_2 : 2 ≤ N1 := le_max_right _ 2
  let α : ℕ → ℝ := fun k => ((b k : ℝ) - 1 / 2) / (2 : ℝ) ^ (2 ^ k)
  have hpow_ge : ∀ k, 2 ≤ k → (16 : ℝ) ≤ (2 : ℝ) ^ (2 ^ k) := by
    intro k hk
    have h1 : 4 ≤ 2 ^ k := by
      have h2 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    have h3 : (2 : ℝ) ^ 4 ≤ (2 : ℝ) ^ (2 ^ k) := pow_le_pow_right₀ (by norm_num) h1
    linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
  have hα_bd : ∀ k, N1 ≤ k → |α k - 1| < 1 / 4 := by
    intro k hk
    have hkN0 : N0 ≤ k := le_trans hN1_N0 hk
    have hk2 : 2 ≤ k := le_trans hN1_2 hk
    have hdist : |(b k : ℝ) / (2 : ℝ) ^ (2 ^ k) - 1| < 1 / 8 := by
      simpa [Real.dist_eq] using hN0 k hkN0
    have hpow16 : (16 : ℝ) ≤ (2 : ℝ) ^ (2 ^ k) := hpow_ge k hk2
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ k) := by positivity
    have hdiff : α k - 1 = ((b k : ℝ) / (2 : ℝ) ^ (2 ^ k) - 1) - (1 / 2) / (2 : ℝ) ^ (2 ^ k) := by
      simp only [α]
      ring
    have hsmall : |(1 / 2 : ℝ) / (2 : ℝ) ^ (2 ^ k)| < 1 / 8 := by
      rw [abs_of_pos (by positivity)]
      rw [div_lt_iff₀ hpow_pos]
      linarith
    calc |α k - 1|
        = |((b k : ℝ) / (2 : ℝ) ^ (2 ^ k) - 1) - (1 / 2) / (2 : ℝ) ^ (2 ^ k)| := by rw [hdiff]
      _ ≤ |(b k : ℝ) / (2 : ℝ) ^ (2 ^ k) - 1| + |(1 / 2) / (2 : ℝ) ^ (2 ^ k)| := abs_sub _ _
      _ < 1 / 8 + 1 / 8 := add_lt_add hdist hsmall
      _ = 1 / 4 := by norm_num
  have hα_rec : ∀ k, N ≤ k → α (k + 1) = (α k) ^ 2 + 1 / (4 * (2 : ℝ) ^ (2 ^ (k + 1))) := by
    intro k hk
    have hnat : b (k + 1) + b k = b k ^ 2 + 1 := hsyl k hk
    have hreal : (b (k + 1) : ℝ) + (b k : ℝ) = (b k : ℝ) ^ 2 + 1 := by exact_mod_cast hnat
    have hpow_sq : (2 : ℝ) ^ (2 ^ (k + 1)) = ((2 : ℝ) ^ (2 ^ k)) ^ 2 := by
      rw [pow_succ, pow_mul]
    have hpow_ne : (2 : ℝ) ^ (2 ^ k) ≠ 0 := by positivity
    simp only [α]
    rw [hpow_sq]
    have hnum : (b (k + 1) : ℝ) - 1 / 2 = ((b k : ℝ) - 1 / 2) ^ 2 + 1 / 4 := by linarith
    rw [hnum]
    field_simp [hpow_ne]
  by_cases hle : 2 ^ (2 ^ N1) + 1 ≤ b N1
  · have hbase : 1 / (2 * (2 : ℝ) ^ (2 ^ N1)) ≤ α N1 - 1 := by
      have hcast : ((2 ^ (2 ^ N1) + 1 : ℕ) : ℝ) ≤ (b N1 : ℝ) := by exact_mod_cast hle
      push_cast at hcast
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ N1) := by positivity
      simp only [α]
      rw [le_sub_iff_add_le, le_div_iff₀ hpow_pos, add_mul, one_mul]
      have h1 : 1 / (2 * (2 : ℝ) ^ (2 ^ N1)) * (2 : ℝ) ^ (2 ^ N1) = 1 / 2 := by field_simp
      linarith
    have hαN1_ge : 0 < α N1 - 1 := lt_of_lt_of_le (by positivity) hbase
    have hind : ∀ j : ℕ, (2 : ℝ) ^ j * (α N1 - 1) ≤ α (N1 + j) - 1 := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hkN : N ≤ N1 + j := le_trans hN1_N (Nat.le_add_right N1 j)
        have hrec := hα_rec (N1 + j) hkN
        have hpos_j : 0 < (2 : ℝ) ^ j * (α N1 - 1) := by positivity
        have hα_ge1 : 1 ≤ α (N1 + j) := by linarith
        have hstep : 2 * (α (N1 + j) - 1) ≤ α (N1 + j + 1) - 1 := by
          rw [hrec]
          have hterm : 0 < 1 / (4 * (2 : ℝ) ^ (2 ^ (N1 + j + 1))) := by positivity
          nlinarith
        calc (2 : ℝ) ^ (j + 1) * (α N1 - 1)
            = 2 * ((2 : ℝ) ^ j * (α N1 - 1)) := by rw [pow_succ]; ring
          _ ≤ 2 * (α (N1 + j) - 1) := by linarith
          _ ≤ α (N1 + (j + 1)) - 1 := by simpa [Nat.add_assoc] using hstep
    have hcontra := hind (2 ^ N1)
    have hhalf : (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (2 ^ N1) * (α N1 - 1) := by
      calc (1 / 2 : ℝ)
          = (2 : ℝ) ^ (2 ^ N1) * (1 / (2 * (2 : ℝ) ^ (2 ^ N1))) := by field_simp
        _ ≤ (2 : ℝ) ^ (2 ^ N1) * (α N1 - 1) := mul_le_mul_of_nonneg_left hbase (by positivity)
    have hlt := hα_bd (N1 + 2 ^ N1) (Nat.le_add_right N1 (2 ^ N1))
    rw [abs_lt] at hlt
    linarith
  · push Not at hle
    have hbN1 : b N1 ≤ 2 ^ (2 ^ N1) := by omega
    have hgap_of_le : ∀ k, b k ≤ 2 ^ (2 ^ k) → 1 / (2 * (2 : ℝ) ^ (2 ^ k)) ≤ 1 - α k := by
      intro k hbk
      have hcast : (b k : ℝ) ≤ ((2 ^ (2 ^ k) : ℕ) : ℝ) := by exact_mod_cast hbk
      push_cast at hcast
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ k) := by positivity
      simp only [α]
      rw [le_sub_iff_add_le]
      have hrew : 1 / (2 * (2 : ℝ) ^ (2 ^ k)) + ((b k : ℝ) - 1 / 2) / (2 : ℝ) ^ (2 ^ k)
          = (b k : ℝ) / (2 : ℝ) ^ (2 ^ k) := by
        have hne : (2 : ℝ) ^ (2 ^ k) ≠ 0 := ne_of_gt hpow_pos
        field_simp [hne]
        ring
      rw [hrew, div_le_one hpow_pos]
      exact hcast
    have hbase : 1 / (2 * (2 : ℝ) ^ (2 ^ N1)) ≤ 1 - α N1 := hgap_of_le N1 hbN1
    have hind : ∀ j : ℕ, b (N1 + j) ≤ 2 ^ (2 ^ (N1 + j)) ∧
        (3 / 2 : ℝ) ^ j * (1 - α N1) ≤ 1 - α (N1 + j) := by
      intro j
      induction j with
      | zero =>
        simp [hbN1]
      | succ j ih =>
        obtain ⟨hbj, hαj⟩ := ih
        have hkN : N ≤ N1 + j := le_trans hN1_N (Nat.le_add_right N1 j)
        have hkN1 : N1 ≤ N1 + j := Nat.le_add_right N1 j
        have hk2 : 2 ≤ N1 + j := le_trans hN1_2 hkN1
        have hb_succ : b (N1 + (j + 1)) ≤ 2 ^ (2 ^ (N1 + (j + 1))) := by
          have hs := hsyl (N1 + j) hkN
          have hp := hpos (N1 + j)
          have h1 : b (N1 + j + 1) ≤ b (N1 + j) ^ 2 := by omega
          have h2 : b (N1 + j) ^ 2 ≤ (2 ^ (2 ^ (N1 + j))) ^ 2 := Nat.pow_le_pow_left hbj 2
          have h3 : (2 ^ (2 ^ (N1 + j))) ^ 2 = 2 ^ (2 ^ (N1 + j + 1)) := by
            rw [← pow_mul, ← pow_succ]
          have h4 : N1 + (j + 1) = N1 + j + 1 := (Nat.add_assoc N1 j 1).symm
          rw [h4]
          exact le_trans h1 (h3 ▸ h2)
        refine ⟨hb_succ, ?_⟩
        have hgap_k : 1 / (2 * (2 : ℝ) ^ (2 ^ (N1 + j))) ≤ 1 - α (N1 + j) := hgap_of_le (N1 + j) hbj
        have hpow16 : (16 : ℝ) ≤ (2 : ℝ) ^ (2 ^ (N1 + j)) := hpow_ge (N1 + j) hk2
        have hpow_sq : (2 : ℝ) ^ (2 ^ (N1 + j + 1)) = ((2 : ℝ) ^ (2 ^ (N1 + j))) ^ 2 := by
          rw [pow_succ, pow_mul]
        have herr : 1 / (4 * (2 : ℝ) ^ (2 ^ (N1 + j + 1))) ≤ (1 / 4) * (1 - α (N1 + j)) := by
          have h1 : 1 / (4 * (2 : ℝ) ^ (2 ^ (N1 + j + 1))) ≤ (1 / 4) * (1 / (2 * (2 : ℝ) ^ (2 ^ (N1 + j)))) := by
            rw [hpow_sq]
            rw [div_le_iff₀ (by positivity)]
            have hne : (2 : ℝ) ^ (2 ^ (N1 + j)) ≠ 0 := by positivity
            have hmul : (1 / 4 : ℝ) * (1 / (2 * (2 : ℝ) ^ (2 ^ (N1 + j)))) * (4 * ((2 : ℝ) ^ (2 ^ (N1 + j))) ^ 2)
                = (1 / 2 : ℝ) * (2 : ℝ) ^ (2 ^ (N1 + j)) := by field_simp [hne]
            rw [hmul]
            linarith
          linarith
        have hbd := hα_bd (N1 + j) hkN1
        rw [abs_lt] at hbd
        have hrec := hα_rec (N1 + j) hkN
        have hstep : (3 / 2 : ℝ) * (1 - α (N1 + j)) ≤ 1 - α (N1 + j + 1) := by
          rw [hrec]
          have h1m : 0 < 1 - α (N1 + j) := lt_of_lt_of_le (by positivity) hgap_k
          nlinarith
        calc (3 / 2 : ℝ) ^ (j + 1) * (1 - α N1)
            = (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ j * (1 - α N1)) := by rw [pow_succ]; ring
          _ ≤ (3 / 2 : ℝ) * (1 - α (N1 + j)) := by linarith
          _ ≤ 1 - α (N1 + (j + 1)) := by simpa [Nat.add_assoc] using hstep
    have hcontra := (hind (2 * 2 ^ N1)).2
    have h32_ge : (2 : ℝ) ^ (2 ^ N1) ≤ (3 / 2 : ℝ) ^ (2 * 2 ^ N1) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) (2 ^ N1)
    have hhalf : (1 / 2 : ℝ) ≤ (3 / 2 : ℝ) ^ (2 * 2 ^ N1) * (1 - α N1) := by
      calc (1 / 2 : ℝ)
          = (2 : ℝ) ^ (2 ^ N1) * (1 / (2 * (2 : ℝ) ^ (2 ^ N1))) := by field_simp
        _ ≤ (2 : ℝ) ^ (2 ^ N1) * (1 - α N1) := mul_le_mul_of_nonneg_left hbase (by positivity)
        _ ≤ (3 / 2 : ℝ) ^ (2 * 2 ^ N1) * (1 - α N1) := mul_le_mul_of_nonneg_right h32_ge (le_trans (by positivity) hbase)
    have hlt := hα_bd (N1 + 2 * 2 ^ N1) (Nat.le_add_right N1 (2 * 2 ^ N1))
    rw [abs_lt] at hlt
    linarith

private lemma c26_P_eq_succ_implies_sylvester
    (b P : ℕ → ℕ)
    (hPpos : ∀ n, 0 < P n)
    (hrec : ∀ n, P (n + 2) + b n ^ 2 * P n = (b (n + 1) + b n) * P (n + 1))
    (N : ℕ) (hbound : ∀ k, N ≤ k → P (k + 2) < 2 * P (k + 1))
    (m : ℕ) (hm : N ≤ m) (heq : P (m + 1) = P m) :
    ∀ k, m ≤ k → b (k + 1) + b k = b k ^ 2 + 1 := by
  have hstep : ∀ j, P (m + j + 1) = P (m + j) ∧ b (m + j + 1) + b (m + j) = b (m + j) ^ 2 + 1 := by
    intro j
    induction j with
    | zero =>
      simp only [Nat.add_zero]
      refine ⟨heq, ?_⟩
      have h1 := hrec m
      have h2 := hbound m hm
      have h3 := hPpos (m + 2)
      have hP0 : 0 < P m := hPpos m
      rw [heq] at h1 h2
      have hlt1 : b m ^ 2 * P m < (b (m + 1) + b m) * P m := by omega
      have hlt2 : (b (m + 1) + b m) * P m < (b m ^ 2 + 2) * P m := by nlinarith
      have hle1 : b m ^ 2 < b (m + 1) + b m := (mul_lt_mul_iff_left₀ hP0).mp hlt1
      have hle2 : b (m + 1) + b m < b m ^ 2 + 2 := (mul_lt_mul_iff_left₀ hP0).mp hlt2
      omega
    | succ j ih =>
      have hprev_eq : P (m + j + 1) = P (m + j) := ih.1
      have hprev_syl : b (m + j + 1) + b (m + j) = b (m + j) ^ 2 + 1 := ih.2
      have hrec_prev := hrec (m + j)
      have hnext_eq : P (m + (j + 1) + 1) = P (m + (j + 1)) := by
        have h1 : P (m + j + 2) + b (m + j) ^ 2 * P (m + j) =
            (b (m + j) ^ 2 + 1) * P (m + j + 1) := by
          rw [hrec_prev, hprev_syl]
        rw [hprev_eq] at h1
        have : P (m + j + 2) = P (m + j) := by nlinarith
        simpa [Nat.add_assoc] using this.trans hprev_eq.symm
      refine ⟨hnext_eq, ?_⟩
      have h1 := hrec (m + (j + 1))
      have h2 := hbound (m + (j + 1)) (by omega)
      have h3 := hPpos (m + (j + 1) + 2)
      have hP0 : 0 < P (m + (j + 1)) := hPpos _
      rw [hnext_eq] at h1 h2
      have hlt1 : b (m + (j + 1)) ^ 2 * P (m + (j + 1)) <
          (b (m + (j + 1) + 1) + b (m + (j + 1))) * P (m + (j + 1)) := by omega
      have hlt2 : (b (m + (j + 1) + 1) + b (m + (j + 1))) * P (m + (j + 1)) <
          (b (m + (j + 1)) ^ 2 + 2) * P (m + (j + 1)) := by nlinarith
      have hle1 : b (m + (j + 1)) ^ 2 < b (m + (j + 1) + 1) + b (m + (j + 1)) :=
        (mul_lt_mul_iff_left₀ hP0).mp hlt1
      have hle2 : b (m + (j + 1) + 1) + b (m + (j + 1)) < b (m + (j + 1)) ^ 2 + 2 :=
        (mul_lt_mul_iff_left₀ hP0).mp hlt2
      omega
  intro k hk
  have hk_eq : m + (k - m) = k := by omega
  simpa [hk_eq] using (hstep (k - m)).2

private lemma c27_prod_two_pow_two_pow (n : ℕ) :
    ∏ k ∈ Finset.range n, (2 : ℝ) ^ (2 ^ k) = (2 : ℝ) ^ (2 ^ n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, ← pow_add]
    congr 1
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

private lemma c28_fixed_lattice_identity (b u v : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / (u n * b n - v n).gcd (v n * b n))
    (hv_step : ∀ n, v (n + 1) = v n * b n / (u n * b n - v n).gcd (v n * b n)) (n : ℕ) :
    (c5_P b u v n : ℝ) - ((v 0 : ℝ) / 2) * c21_X b n = (c5_P b u v (n + 1) : ℝ) / (b n : ℝ) := by
  have hvG : ∀ m, v m * ∏ k ∈ Finset.range m, Nat.gcd (u k * b k - v k) (v k * b k) =
      v 0 * ∏ k ∈ Finset.range m, b k := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hvm : v (m + 1) * Nat.gcd (u m * b m - v m) (v m * b m) = v m * b m := by
        rw [hv_step m]
        exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
      calc v (m + 1) * ((∏ k ∈ Finset.range m, Nat.gcd (u k * b k - v k) (v k * b k)) *
              Nat.gcd (u m * b m - v m) (v m * b m))
          = (v (m + 1) * Nat.gcd (u m * b m - v m) (v m * b m)) *
              (∏ k ∈ Finset.range m, Nat.gcd (u k * b k - v k) (v k * b k)) := by ring
        _ = (v m * b m) * (∏ k ∈ Finset.range m, Nat.gcd (u k * b k - v k) (v k * b k)) := by rw [hvm]
        _ = (v m * ∏ k ∈ Finset.range m, Nat.gcd (u k * b k - v k) (v k * b k)) * b m := by ring
        _ = (v 0 * ∏ k ∈ Finset.range m, b k) * b m := by rw [ih]
        _ = v 0 * ((∏ k ∈ Finset.range m, b k) * b m) := by ring
  have hP_nat : c5_P b u v (n + 1) + v 0 * ∏ k ∈ Finset.range n, b k = b n * c5_P b u v n := by
    have hun : u (n + 1) * Nat.gcd (u n * b n - v n) (v n * b n) = u n * b n - v n := by
      rw [hu_step n]
      exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have hP1 : c5_P b u v (n + 1) =
        (u n * b n - v n) * ∏ k ∈ Finset.range n, Nat.gcd (u k * b k - v k) (v k * b k) := by
      dsimp only [c5_P]
      rw [Finset.prod_range_succ]
      calc u (n + 1) * ((∏ k ∈ Finset.range n, Nat.gcd (u k * b k - v k) (v k * b k)) *
              Nat.gcd (u n * b n - v n) (v n * b n))
          = (u (n + 1) * Nat.gcd (u n * b n - v n) (v n * b n)) *
              ∏ k ∈ Finset.range n, Nat.gcd (u k * b k - v k) (v k * b k) := by ring
        _ = (u n * b n - v n) * ∏ k ∈ Finset.range n, Nat.gcd (u k * b k - v k) (v k * b k) := by
            rw [hun]
    rw [hP1, ← hvG n, ← add_mul, Nat.sub_add_cancel (le_of_lt (hlt n))]
    dsimp only [c5_P]
    ring
  have hP_real : (c5_P b u v (n + 1) : ℝ) + (v 0 : ℝ) * (∏ k ∈ Finset.range n, (b k : ℝ)) =
      (b n : ℝ) * (c5_P b u v n : ℝ) := by
    exact_mod_cast hP_nat
  have hX : c21_X b n = 2 * (∏ k ∈ Finset.range n, (b k : ℝ)) / (b n : ℝ) := by
    dsimp only [c21_X]
    rw [Finset.prod_div_distrib, c27_prod_two_pow_two_pow]
    have h2 : (2 : ℝ) ^ (2 ^ n) = (2 : ℝ) ^ (2 ^ n - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega
    have h2ne : (2 : ℝ) ^ (2 ^ n - 1) ≠ 0 := by positivity
    have hbne : (b n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hpos n))
    rw [h2]
    field_simp [h2ne, hbne]
  have hbne : (b n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hpos n))
  rw [hX]
  field_simp [hbne]
  linarith

private lemma c36_toy_P_ne_succ_eventually (b P : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    (hPpos : ∀ n, 0 < P n)
    (hrec : ∀ n, P (n + 2) + b n ^ 2 * P n = (b (n + 1) + b n) * P (n + 1))
    (hPratio : Filter.Tendsto (fun n => (P (n + 1) : ℝ) / (P n : ℝ)) Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop, P (n + 1) ≠ P n := by
  have hlt2 : ∀ᶠ n in Filter.atTop, (P (n + 1) : ℝ) / (P n : ℝ) < 2 := by
    have hmem : Set.Iio (2 : ℝ) ∈ nhds (1 : ℝ) := Iio_mem_nhds (by norm_num)
    exact hPratio.eventually hmem
  rcases Filter.eventually_atTop.mp hlt2 with ⟨N, hN⟩
  have hbound : ∀ k, N ≤ k → P (k + 2) < 2 * P (k + 1) := by
    intro k hk
    have h1 := hN (k + 1) (by omega)
    have hP1 : (0 : ℝ) < (P (k + 1) : ℝ) := Nat.cast_pos.mpr (hPpos (k + 1))
    have h2 : (P (k + 2) : ℝ) < 2 * (P (k + 1) : ℝ) := (div_lt_iff₀ hP1).mp h1
    exact_mod_cast h2
  refine Filter.eventually_atTop.mpr ⟨N, fun m hm heq => ?_⟩
  have hsyl := c26_P_eq_succ_implies_sylvester b P hPpos hrec N hbound m hm heq
  exact c25_not_eventually_sylvester b hpos hlim m hsyl

private def c51_B (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => c51_B b n * b n

private def c51_L (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.lcm (c51_L b n) (b n)

private def c51_D (b : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => c51_D b n * Nat.gcd (c51_L b n) (b n)

private lemma c51_D_mul_L_eq_B (b : ℕ → ℕ) (n : ℕ) :
    c51_D b n * c51_L b n = c51_B b n := by
  induction n with
  | zero => simp [c51_D, c51_L, c51_B]
  | succ n ih =>
    simp only [c51_D, c51_L, c51_B]
    calc c51_D b n * Nat.gcd (c51_L b n) (b n) * Nat.lcm (c51_L b n) (b n)
        = c51_D b n * (Nat.gcd (c51_L b n) (b n) * Nat.lcm (c51_L b n) (b n)) := by ring
      _ = c51_D b n * (c51_L b n * b n) := by rw [Nat.gcd_mul_lcm]
      _ = (c51_D b n * c51_L b n) * b n := by ring
      _ = c51_B b n * b n := by rw [ih]

private lemma c51_first_order_rec_int (b P : ℕ → ℕ)
    (hrec : ∀ n, P (n + 2) + (b n) ^ 2 * P n = (b (n + 1) + b n) * P (n + 1))
    (n : ℕ) :
    (b n : ℤ) * (P n : ℤ) - (P (n + 1) : ℤ) =
      ((b 0 : ℤ) * (P 0 : ℤ) - (P 1 : ℤ)) * (c51_B b n : ℤ) := by
  induction n with
  | zero => simp [c51_B]
  | succ n ih =>
    have h := congrArg (fun k : ℕ => (k : ℤ)) (hrec n)
    push_cast at h
    simp only [c51_B, Nat.cast_mul]
    calc (b (n + 1) : ℤ) * (P (n + 1) : ℤ) - (P (n + 2) : ℤ)
        = (b n : ℤ) * ((b n : ℤ) * (P n : ℤ) - (P (n + 1) : ℤ)) := by linarith
      _ = (b n : ℤ) * (((b 0 : ℤ) * (P 0 : ℤ) - (P 1 : ℤ)) * (c51_B b n : ℤ)) := by rw [ih]
      _ = ((b 0 : ℤ) * (P 0 : ℤ) - (P 1 : ℤ)) * ((c51_B b n : ℤ) * (b n : ℤ)) := by ring

private lemma c51_toy_lcm_defect_dvd_P (b P : ℕ → ℕ)
    (hrec : ∀ n, P (n + 2) + (b n) ^ 2 * P n = (b (n + 1) + b n) * P (n + 1)) :
    ∀ n, c51_D b n ∣ P n := by
  intro n
  induction n with
  | zero => simp [c51_D]
  | succ n ih =>
    have hd1 : c51_D b (n + 1) ∣ b n * P n := by
      rw [c51_D, mul_comm (b n) (P n)]
      exact mul_dvd_mul ih (Nat.gcd_dvd_right (c51_L b n) (b n))
    have hd2 : c51_D b (n + 1) ∣ c51_B b n := by
      rw [← c51_D_mul_L_eq_B b n, c51_D]
      exact mul_dvd_mul_left (c51_D b n) (Nat.gcd_dvd_left (c51_L b n) (b n))
    have hd1z : (c51_D b (n + 1) : ℤ) ∣ (b n : ℤ) * (P n : ℤ) := by
      exact_mod_cast hd1
    have hd2z : (c51_D b (n + 1) : ℤ) ∣
        ((b 0 : ℤ) * (P 0 : ℤ) - (P 1 : ℤ)) * (c51_B b n : ℤ) :=
      dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hd2) _
    have hsub := dvd_sub hd1z hd2z
    have heq : (b n : ℤ) * (P n : ℤ) -
        ((b 0 : ℤ) * (P 0 : ℤ) - (P 1 : ℤ)) * (c51_B b n : ℤ) = (P (n + 1) : ℤ) := by
      have h1 := c51_first_order_rec_int b P hrec n
      linarith
    rw [heq] at hsub
    exact Int.natCast_dvd_natCast.mp hsub

private lemma c51_D_dvd_G_and_G_eq_gcd_P_RB (b P : ℕ → ℕ)
    (hrec : ∀ n, P (n + 2) + (b n) ^ 2 * P n = (b (n + 1) + b n) * P (n + 1))
    (n : ℕ) :
    c51_D b n ∣ P n ∧
      c51_D b n ∣ Nat.gcd (P n) (P (n + 1)) ∧
      Nat.gcd (P n) (P (n + 1)) =
        Nat.gcd (P n) (Int.natAbs ((b 0 : ℤ) * (P 0 : ℤ) - (P 1 : ℤ)) * c51_B b n) := by
  have hdP : c51_D b n ∣ P n := c51_toy_lcm_defect_dvd_P b P hrec n
  have hdP1 : c51_D b n ∣ P (n + 1) :=
    dvd_trans (dvd_mul_right (c51_D b n) (Nat.gcd (c51_L b n) (b n)))
      (c51_toy_lcm_defect_dvd_P b P hrec (n + 1))
  refine ⟨hdP, Nat.dvd_gcd hdP hdP1, ?_⟩
  set R0 : ℤ := (b 0 : ℤ) * (P 0 : ℤ) - (P 1 : ℤ)
  have h1 : (P (n + 1) : ℤ) = (b n : ℤ) * (P n : ℤ) - R0 * (c51_B b n : ℤ) := by
    have hr := c51_first_order_rec_int b P hrec n
    linarith
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    have hzd1 : (Nat.gcd (P n) (P (n + 1)) : ℤ) ∣ (P n : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have hzd2 : (Nat.gcd (P n) (P (n + 1)) : ℤ) ∣ (P (n + 1) : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have hzd3 : (Nat.gcd (P n) (P (n + 1)) : ℤ) ∣ R0 * (c51_B b n : ℤ) := by
      have : R0 * (c51_B b n : ℤ) = (b n : ℤ) * (P n : ℤ) - (P (n + 1) : ℤ) := by linarith
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_right hzd1 _) hzd2
    have hnat := Int.natCast_dvd.mp hzd3
    simpa [Int.natAbs_mul] using hnat
  · apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    have hzd1 : (Nat.gcd (P n) (R0.natAbs * c51_B b n) : ℤ) ∣ (P n : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have hzd2 : (Nat.gcd (P n) (R0.natAbs * c51_B b n) : ℤ) ∣ R0 * (c51_B b n : ℤ) := by
      rw [Int.natCast_dvd]
      simpa [Int.natAbs_mul] using Nat.gcd_dvd_right (P n) (R0.natAbs * c51_B b n)
    have hzd3 : (Nat.gcd (P n) (R0.natAbs * c51_B b n) : ℤ) ∣ (P (n + 1) : ℤ) := by
      rw [h1]
      exact dvd_sub (dvd_mul_of_dvd_right hzd1 _) hzd2
    exact Int.natCast_dvd_natCast.mp hzd3

private lemma c51_B_pos (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n) (n : ℕ) :
    0 < c51_B b n := by
  induction n with
  | zero => simp [c51_B]
  | succ n ih => exact Nat.mul_pos ih (hpos n)

private lemma c52_rat_sum_reduced_P_exists (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    (hrat : ¬ Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ))) :
    ∃ (u v : ℕ → ℕ),
      (∀ n, 0 < v n) ∧
      (∀ n, 0 < c5_P b u v n) ∧
      (∀ n, c5_P b u v (n + 2) + (b n) ^ 2 * c5_P b u v n =
        (b (n + 1) + b n) * c5_P b u v (n + 1)) ∧
      Filter.Tendsto (fun n => (c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ))
        Filter.atTop (nhds 1) ∧
      (∀ᶠ n in Filter.atTop, c5_P b u v (n + 1) ≠ c5_P b u v n) ∧
      (∀ n, (c5_P b u v n : ℝ) - ((v 0 : ℝ) / 2) * c21_X b n =
        (c5_P b u v (n + 1) : ℝ) / (b n : ℝ)) := by
  rw [Irrational, Set.mem_range, not_not] at hrat
  obtain ⟨q, hq⟩ := hrat
  have hsumm : Summable (fun n => (1 : ℝ) / (b n : ℝ)) := c2_summable_inv b hpos hlim
  obtain ⟨u, v, hu, hv, _hcop, hsum, hlt, hu_step, hv_step⟩ :=
    c2_reduced_tail_exists b hpos hsumm q hq.symm
  have hPpos : ∀ n, 0 < c5_P b u v n := c5_P_pos b u v hpos hu hv
  have hrec : ∀ n, c5_P b u v (n + 2) + (b n) ^ 2 * c5_P b u v n =
      (b (n + 1) + b n) * c5_P b u v (n + 1) :=
    c5_P_second_order_rec b u v hpos hu hv hlt hu_step hv_step
  have hratio_inv :=
    c5_P_ratio_tendsto_one b u v hpos hlim hu hv hsum hlt hu_step hv_step
  have hratio : Filter.Tendsto
      (fun n => (c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ)) Filter.atTop (nhds 1) := by
    have h1 := hratio_inv.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simp only [inv_div, inv_one] at h1
    exact h1
  have hne : ∀ᶠ n in Filter.atTop, c5_P b u v (n + 1) ≠ c5_P b u v n :=
    c36_toy_P_ne_succ_eventually b (c5_P b u v) hpos hlim hPpos hrec hratio
  have hlat : ∀ n, (c5_P b u v n : ℝ) - ((v 0 : ℝ) / 2) * c21_X b n =
      (c5_P b u v (n + 1) : ℝ) / (b n : ℝ) :=
    c28_fixed_lattice_identity b u v hpos hlt hu_step hv_step
  exact ⟨u, v, hv, hPpos, hrec, hratio, hne, hlat⟩

private lemma c53_D_pos (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n) (n : ℕ) : 0 < c51_D b n := by
  have hB : 0 < c51_B b n := c51_B_pos b hpos n
  rw [← c51_D_mul_L_eq_B b n] at hB
  exact Nat.pos_of_mul_pos_right hB

private lemma c53_D_dvd_of_le (b : ℕ → ℕ) {m n : ℕ} (h : m ≤ n) : c51_D b m ∣ c51_D b n := by
  induction h with
  | refl => exact dvd_rfl
  | step _ ih => exact dvd_trans ih (dvd_mul_right _ _)

private lemma c53_r_eventually_half_step (b P : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n) (hPpos : ∀ n, 0 < P n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    (hratio : Filter.Tendsto (fun n => (P (n + 1) : ℝ) / (P n : ℝ)) Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop,
      (P (n + 2) : ℝ) / (b (n + 1) : ℝ) ≤ (1 / 2 : ℝ) * ((P (n + 1) : ℝ) / (b n : ℝ)) := by
  have hlo : ∀ᶠ n in Filter.atTop, (3 / 4 : ℝ) < (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) :=
    (tendsto_order.mp hlim).1 (3 / 4) (by norm_num)
  have hhi : ∀ᶠ n in Filter.atTop, (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) < 5 / 4 :=
    (tendsto_order.mp hlim).2 (5 / 4) (by norm_num)
  have hPr : ∀ᶠ n in Filter.atTop, (P (n + 1) : ℝ) / (P n : ℝ) < 2 :=
    (tendsto_order.mp hratio).2 2 (by norm_num)
  rcases Filter.eventually_atTop.mp (hlo.and (hhi.and hPr)) with ⟨N, hN⟩
  refine Filter.eventually_atTop.mpr ⟨max N 2, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
  have hpow1_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ (n + 1)) := by positivity
  have hpow_ge : (16 : ℝ) ≤ (2 : ℝ) ^ (2 ^ n) := by
    have h4 : 4 ≤ 2 ^ n := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn2
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (2 : ℝ) ^ (2 ^ n) := pow_le_pow_right₀ (by norm_num) h4
  have hpow_sq : (2 : ℝ) ^ (2 ^ (n + 1)) = ((2 : ℝ) ^ (2 ^ n)) ^ 2 := by
    rw [pow_succ, pow_mul, sq]
  have hbn_hi : (b n : ℝ) < (5 / 4 : ℝ) * (2 : ℝ) ^ (2 ^ n) :=
    (div_lt_iff₀ hpow_pos).mp (hN n hnN).2.1
  have hbn1_lo : (3 / 4 : ℝ) * (2 : ℝ) ^ (2 ^ (n + 1)) < (b (n + 1) : ℝ) :=
    (lt_div_iff₀ hpow1_pos).mp (hN (n + 1) (by omega)).1
  have h4b : 4 * (b n : ℝ) ≤ (b (n + 1) : ℝ) := by nlinarith
  have hPn1 : (0 : ℝ) < (P (n + 1) : ℝ) := by exact_mod_cast hPpos (n + 1)
  have hP2 : (P (n + 2) : ℝ) < 2 * (P (n + 1) : ℝ) :=
    (div_lt_iff₀ hPn1).mp (hN (n + 1) (by omega)).2.2
  have hbn_pos : (0 : ℝ) < (b n : ℝ) := by exact_mod_cast hpos n
  have hbn1_pos : (0 : ℝ) < (b (n + 1) : ℝ) := by exact_mod_cast hpos (n + 1)
  rw [div_le_iff₀ hbn1_pos]
  have haux : (1 / 2 : ℝ) * ((P (n + 1) : ℝ) / (b n : ℝ)) * (b (n + 1) : ℝ) =
      (P (n + 1) : ℝ) * ((b (n + 1) : ℝ) / (2 * (b n : ℝ))) := by ring
  rw [haux]
  have hdiv : (2 : ℝ) ≤ (b (n + 1) : ℝ) / (2 * (b n : ℝ)) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  nlinarith

private lemma c53_r_tendsto_zero_and_strictAnti (b P : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n) (hPpos : ∀ n, 0 < P n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    (hratio : Filter.Tendsto (fun n => (P (n + 1) : ℝ) / (P n : ℝ)) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => (P (n + 1) : ℝ) / (b n : ℝ)) Filter.atTop (nhds 0) ∧
    ∃ N : ℕ, ∀ m n, N ≤ m → m < n →
      (P (n + 1) : ℝ) / (b n : ℝ) < (P (m + 1) : ℝ) / (b m : ℝ) := by
  rcases Filter.eventually_atTop.mp (c53_r_eventually_half_step b P hpos hPpos hlim hratio) with ⟨N, hN⟩
  have hrpos : ∀ k, (0 : ℝ) < (P (k + 1) : ℝ) / (b k : ℝ) := fun k =>
    div_pos (by exact_mod_cast hPpos (k + 1)) (by exact_mod_cast hpos k)
  have hgeom : ∀ k, (P (N + k + 1) : ℝ) / (b (N + k) : ℝ) ≤
      ((1 / 2 : ℝ) ^ k) * ((P (N + 1) : ℝ) / (b N : ℝ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hs := hN (N + k) (by omega)
      have hpow : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by rw [pow_succ']
      rw [hpow, mul_assoc]
      have hidx : N + (k + 1) = N + k + 1 := by omega
      rw [hidx]
      linarith [mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have htend_shift : Filter.Tendsto (fun k => (P (N + k + 1) : ℝ) / (b (N + k) : ℝ))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun k => le_of_lt (hrpos (N + k))) hgeom ?_
    have h0 : Filter.Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k) * ((P (N + 1) : ℝ) / (b N : ℝ)))
        Filter.atTop (nhds (0 * ((P (N + 1) : ℝ) / (b N : ℝ)))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
    simpa using h0
  have htend : Filter.Tendsto (fun n => (P (n + 1) : ℝ) / (b n : ℝ)) Filter.atTop (nhds 0) := by
    rw [← Filter.tendsto_add_atTop_iff_nat N]
    simpa [Nat.add_comm] using htend_shift
  refine ⟨htend, N, fun m n hm hmn => ?_⟩
  have hstep : ∀ k, N ≤ k → (P (k + 2) : ℝ) / (b (k + 1) : ℝ) < (P (k + 1) : ℝ) / (b k : ℝ) := by
    intro k hk; linarith [hN k hk, hrpos k]
  induction hmn with
  | refl => exact hstep m hm
  | step hlt ih => exact lt_trans (hstep _ (le_trans hm (le_of_lt hlt))) ih

private lemma c54_rat_sum_X_step_div_D_eventually (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    (hrat : ¬ Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop,
      c * (c51_D b n : ℝ) ≤ |c21_X b (n + 1) - c21_X b n| := by
  rcases c52_rat_sum_reduced_P_exists b hpos hlim hrat with
    ⟨u, v, hvpos, hPpos, hrec, hratio, hne, hlat⟩
  have hr0 := (c53_r_tendsto_zero_and_strictAnti b (c5_P b u v) hpos hPpos hlim hratio).1
  have hr_small : ∀ᶠ n in Filter.atTop, (c5_P b u v (n + 1) : ℝ) / (b n : ℝ) < 1 / 4 :=
    hr0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
  have hr_small_succ : ∀ᶠ n in Filter.atTop, (c5_P b u v (n + 2) : ℝ) / (b (n + 1) : ℝ) < 1 / 4 :=
    (Filter.tendsto_add_atTop_nat 1).eventually hr_small
  have hv0_pos : (0 : ℝ) < (v 0 : ℝ) := Nat.cast_pos.mpr (hvpos 0)
  have hκ_pos : (0 : ℝ) < (v 0 : ℝ) / 2 := by positivity
  refine ⟨1 / (2 * ((v 0 : ℝ) / 2)), by positivity, ?_⟩
  filter_upwards [hne, hr_small, hr_small_succ] with n hn_ne hrn hrn1
  have hD_dvd_n : c51_D b n ∣ c5_P b u v n :=
    (c51_D_dvd_G_and_G_eq_gcd_P_RB b (c5_P b u v) hrec n).1
  have hD_dvd_n1 : c51_D b n ∣ c5_P b u v (n + 1) :=
    dvd_trans (c53_D_dvd_of_le b (Nat.le_succ n))
      ((c51_D_dvd_G_and_G_eq_gcd_P_RB b (c5_P b u v) hrec (n + 1)).1)
  have hD_dvd_diff : (c51_D b n : ℤ) ∣ ((c5_P b u v (n + 1) : ℤ) - (c5_P b u v n : ℤ)) :=
    dvd_sub (Int.natCast_dvd_natCast.mpr hD_dvd_n1) (Int.natCast_dvd_natCast.mpr hD_dvd_n)
  have hdiff_ne : ((c5_P b u v (n + 1) : ℤ) - (c5_P b u v n : ℤ)) ≠ 0 := by
    intro h0; apply hn_ne; omega
  have hD_le_abs_int : (c51_D b n : ℤ) ≤ |(c5_P b u v (n + 1) : ℤ) - (c5_P b u v n : ℤ)| := by
    rcases hD_dvd_diff with ⟨k, hk⟩
    have hk_ne : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; exact hdiff_ne hk
    have hk_abs : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
    have hD_nn : (0 : ℤ) ≤ (c51_D b n : ℤ) := Int.natCast_nonneg _
    rw [hk, abs_mul, abs_of_nonneg hD_nn]
    nlinarith
  have hD_le_abs : (c51_D b n : ℝ) ≤ |(c5_P b u v (n + 1) : ℝ) - (c5_P b u v n : ℝ)| := by
    have hcast : ((c51_D b n : ℤ) : ℝ) ≤
        ((|(c5_P b u v (n + 1) : ℤ) - (c5_P b u v n : ℤ)| : ℤ) : ℝ) :=
      Int.cast_le.mpr hD_le_abs_int
    simpa only [Int.cast_abs, Int.cast_sub, Int.cast_natCast] using hcast
  have hD_ge1 : (1 : ℝ) ≤ (c51_D b n : ℝ) := by exact_mod_cast c53_D_pos b hpos n
  have hrn_nn : (0 : ℝ) ≤ (c5_P b u v (n + 1) : ℝ) / (b n : ℝ) := by positivity
  have hrn1_nn : (0 : ℝ) ≤ (c5_P b u v (n + 2) : ℝ) / (b (n + 1) : ℝ) := by positivity
  have hr_diff : |(c5_P b u v (n + 2) : ℝ) / (b (n + 1) : ℝ) -
      (c5_P b u v (n + 1) : ℝ) / (b n : ℝ)| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> linarith
  have hlat_diff : (c5_P b u v (n + 1) : ℝ) - (c5_P b u v n : ℝ) =
      ((v 0 : ℝ) / 2) * (c21_X b (n + 1) - c21_X b n) +
      ((c5_P b u v (n + 2) : ℝ) / (b (n + 1) : ℝ) - (c5_P b u v (n + 1) : ℝ) / (b n : ℝ)) := by
    linarith [hlat n, hlat (n + 1)]
  have htri : |(c5_P b u v (n + 1) : ℝ) - (c5_P b u v n : ℝ)| ≤
      ((v 0 : ℝ) / 2) * |c21_X b (n + 1) - c21_X b n| + 1 / 2 := by
    rw [hlat_diff]
    have h1 := abs_add_le (((v 0 : ℝ) / 2) * (c21_X b (n + 1) - c21_X b n))
      ((c5_P b u v (n + 2) : ℝ) / (b (n + 1) : ℝ) - (c5_P b u v (n + 1) : ℝ) / (b n : ℝ))
    rw [abs_mul, abs_of_pos hκ_pos] at h1
    linarith
  have hhalf : (1 / 2 : ℝ) * (c51_D b n : ℝ) ≤ ((v 0 : ℝ) / 2) * |c21_X b (n + 1) - c21_X b n| := by
    linarith
  rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith

private lemma c54_irrational_of_X_step_div_D_liminf_zero (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    (hio : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in Filter.atTop,
      |c21_X b (n + 1) - c21_X b n| < ε * (c51_D b n : ℝ)) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  by_contra hrat
  rcases c54_rat_sum_X_step_div_D_eventually b hpos hlim hrat with ⟨c, hc, hev⟩
  rcases ((hio c hc).and_eventually hev).exists with ⟨n, hlt, hle⟩
  linarith

private lemma c56_X_succ_div_X_eq_u_ratio (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n) (k : ℕ) :
    c21_X b (k + 1) / c21_X b k =
      ((b k : ℝ) / (2 : ℝ) ^ (2 ^ k)) ^ 2 / ((b (k + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (k + 1))) := by
  rw [c21_X_succ_div_X b hpos k]
  have h2k : (2 : ℝ) ^ (2 ^ k) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow : (2 : ℝ) ^ (2 ^ (k + 1)) = ((2 : ℝ) ^ (2 ^ k)) ^ 2 := by
    rw [pow_succ, pow_mul]
  rw [hpow, div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 h2k)]

private noncomputable def c57_eps (b : ℕ → ℕ) (n : ℕ) : ℝ :=
  (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - 1

private lemma c58_toy_pow_le_succ_ratio_pow {a : ℝ} (ha : 0 ≤ a) {q p : ℕ} (hqp : (q : ℝ) * a < (p : ℝ)) :
    ∀ᶠ k : ℕ in Filter.atTop,
      (1 + a / ((k : ℝ) + 1)) ^ q ≤ (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ p := by
  have hdiff : 0 < (p : ℝ) - (q : ℝ) * a := sub_pos.mpr hqp
  obtain ⟨K, hK⟩ := exists_nat_gt
    (max ((q : ℝ) * a) (((p : ℝ) * (q : ℝ) * a) / ((p : ℝ) - (q : ℝ) * a)))
  refine Filter.eventually_atTop.2 ⟨K, fun k hk => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  set x : ℝ := 1 / ((k : ℝ) + 1)
  have hx_pos : 0 < x := one_div_pos.mpr hk_pos
  have hK_le : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hqa_lt : (q : ℝ) * a < (k : ℝ) + 1 := by
    linarith [lt_of_le_of_lt (le_max_left _ _) hK]
  have hqax_lt : (q : ℝ) * a * x < 1 := by
    rw [show (q : ℝ) * a * x = ((q : ℝ) * a) / ((k : ℝ) + 1) by simp [x, div_eq_mul_inv]]
    exact (div_lt_one hk_pos).2 hqa_lt
  have hpqa_le : (p : ℝ) * (q : ℝ) * a * x ≤ (p : ℝ) - (q : ℝ) * a := by
    have h2 : ((p : ℝ) * (q : ℝ) * a) / ((p : ℝ) - (q : ℝ) * a) < (k : ℝ) + 1 := by
      linarith [lt_of_le_of_lt (le_max_right _ _) hK]
    have h3 : (p : ℝ) * (q : ℝ) * a < ((p : ℝ) - (q : ℝ) * a) * ((k : ℝ) + 1) := by
      linarith [(div_lt_iff₀ hdiff).1 h2]
    rw [show (p : ℝ) * (q : ℝ) * a * x = ((p : ℝ) * (q : ℝ) * a) / ((k : ℝ) + 1) by
      simp [x, div_eq_mul_inv]]
    exact (div_le_iff₀ hk_pos).2 (le_of_lt h3)
  have h1 : (1 + a / ((k : ℝ) + 1)) ^ q ≤ Real.exp ((q : ℝ) * a * x) := by
    rw [show a / ((k : ℝ) + 1) = a * x by simp [x, div_eq_mul_inv]]
    have hstep : 1 + a * x ≤ Real.exp (a * x) := by linarith [Real.add_one_le_exp (a * x)]
    calc (1 + a * x) ^ q ≤ (Real.exp (a * x)) ^ q := pow_le_pow_left₀ (by positivity) hstep q
      _ = Real.exp ((q : ℝ) * a * x) := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : Real.exp ((q : ℝ) * a * x) ≤ 1 + (p : ℝ) * x := by
    have hpos1 : 0 < 1 - (q : ℝ) * a * x := sub_pos.mpr hqax_lt
    have hexp_neg : 1 - (q : ℝ) * a * x ≤ Real.exp (-((q : ℝ) * a * x)) := by
      linarith [Real.add_one_le_exp (-((q : ℝ) * a * x))]
    have hmul1 : Real.exp ((q : ℝ) * a * x) * (1 - (q : ℝ) * a * x) ≤ 1 := by
      calc Real.exp ((q : ℝ) * a * x) * (1 - (q : ℝ) * a * x)
          ≤ Real.exp ((q : ℝ) * a * x) * Real.exp (-((q : ℝ) * a * x)) :=
            mul_le_mul_of_nonneg_left hexp_neg (le_of_lt (Real.exp_pos _))
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hmul2 : 1 ≤ (1 + (p : ℝ) * x) * (1 - (q : ℝ) * a * x) := by
      have hdiff_nonneg : 0 ≤ ((p : ℝ) - (q : ℝ) * a) - (p : ℝ) * (q : ℝ) * a * x :=
        sub_nonneg.mpr hpqa_le
      nlinarith
    exact le_of_mul_le_mul_right (hmul1.trans hmul2) hpos1
  have h3 : 1 + (p : ℝ) * x ≤ (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ p := by
    have hratio : ((k : ℝ) + 2) / ((k : ℝ) + 1) = 1 + x := by
      dsimp only [x]
      field_simp
      ring
    rw [hratio]
    simpa [mul_comm] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ x) p
  exact h1.trans (h2.trans h3)

private lemma c58_toy_X_mul_one_add_eps_eq_prod (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n) (N : ℕ) :
    (1 + c57_eps b N) * c21_X b N = ∏ k ∈ Finset.range N, (1 + c57_eps b k) := by
  induction N with
  | zero =>
    have hb0 : (0 : ℝ) < (b 0 : ℝ) := Nat.cast_pos.mpr (hpos 0)
    simp only [Finset.range_zero, Finset.prod_empty, c57_eps, c21_X, pow_zero, pow_one,
      Finset.prod_empty]
    field_simp
    ring
  | succ N ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hu_eq : ∀ k, 1 + c57_eps b k = (b k : ℝ) / (2 : ℝ) ^ (2 ^ k) := fun k => by
      simp [c57_eps]
    have hXpos : 0 < c21_X b N := c21_X_pos b hpos N
    have huN1 : 0 < 1 + c57_eps b (N + 1) := by
      rw [hu_eq]
      exact div_pos (Nat.cast_pos.mpr (hpos (N + 1))) (by positivity)
    have hrat := c56_X_succ_div_X_eq_u_ratio b hpos N
    rw [← hu_eq N, ← hu_eq (N + 1)] at hrat
    have hX1 : c21_X b (N + 1) = c21_X b N * ((1 + c57_eps b N) ^ 2 / (1 + c57_eps b (N + 1))) := by
      exact (div_eq_iff (ne_of_gt hXpos)).1 hrat |>.trans (mul_comm _ _)
    rw [hX1]
    field_simp [ne_of_gt huN1]

private lemma c58_irrational_of_eps_drift_repulsion_fail_io (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    (hfail : ∀ c : ℝ, 0 < c → ∃ᶠ n in Filter.atTop,
      (∏ k ∈ Finset.range n, (1 + c57_eps b k)) *
        |2 * c57_eps b n - c57_eps b (n + 1) + (c57_eps b n) ^ 2| < c * (c51_D b n : ℝ)) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  refine c54_irrational_of_X_step_div_D_liminf_zero b hpos hlim fun ε hε => ?_
  have h34 : ∀ᶠ n : ℕ in Filter.atTop, (3 : ℝ) / 4 ≤ 1 + c57_eps b n := by
    have hmem : Set.Ici ((3 : ℝ) / 4) ∈ nhds (1 : ℝ) := Ici_mem_nhds (by norm_num)
    filter_upwards [hlim.eventually hmem] with n hn
    simpa [c57_eps] using hn
  have h34_succ : ∀ᶠ n : ℕ in Filter.atTop, (3 : ℝ) / 4 ≤ 1 + c57_eps b (n + 1) :=
    (Filter.tendsto_add_atTop_nat 1).eventually h34
  have hfreq := (hfail (ε / 2) (by positivity)).and_eventually (h34.and h34_succ)
  refine hfreq.mono fun n hn => ?_
  rcases hn with ⟨hlt, hu0, hu1⟩
  have hXpos : 0 < c21_X b n := c21_X_pos b hpos n
  have hu0_pos : 0 < 1 + c57_eps b n := by linarith
  have hu1_pos : 0 < 1 + c57_eps b (n + 1) := by linarith
  have hrat := c56_X_succ_div_X_eq_u_ratio b hpos n
  have hu_eq : ∀ k, (b k : ℝ) / (2 : ℝ) ^ (2 ^ k) = 1 + c57_eps b k := fun k => by
    simp [c57_eps]
  rw [hu_eq n, hu_eq (n + 1)] at hrat
  have hX1 : c21_X b (n + 1) =
      c21_X b n * ((1 + c57_eps b n) ^ 2 / (1 + c57_eps b (n + 1))) := by
    exact ((div_eq_iff (ne_of_gt hXpos)).1 hrat).trans (mul_comm _ _)
  have hstep_eq : c21_X b (n + 1) - c21_X b n =
      ((∏ k ∈ Finset.range n, (1 + c57_eps b k)) /
        ((1 + c57_eps b n) * (1 + c57_eps b (n + 1)))) *
        (2 * c57_eps b n - c57_eps b (n + 1) + (c57_eps b n) ^ 2) := by
    have hprod := c58_toy_X_mul_one_add_eps_eq_prod b hpos n
    rw [hX1, ← hprod]
    field_simp [ne_of_gt hu0_pos, ne_of_gt hu1_pos]
    ring
  have hprod_nn : 0 ≤ ∏ k ∈ Finset.range n, (1 + c57_eps b k) := by
    refine Finset.prod_nonneg fun k _ => ?_
    rw [← hu_eq k]
    exact div_nonneg (Nat.cast_nonneg _) (by positivity)
  have hden_ge : (1 : ℝ) / 2 ≤ (1 + c57_eps b n) * (1 + c57_eps b (n + 1)) := by nlinarith
  have hden_pos : 0 < (1 + c57_eps b n) * (1 + c57_eps b (n + 1)) := by positivity
  have habs_eq : |c21_X b (n + 1) - c21_X b n| =
      ((∏ k ∈ Finset.range n, (1 + c57_eps b k)) *
        |2 * c57_eps b n - c57_eps b (n + 1) + (c57_eps b n) ^ 2|) /
        ((1 + c57_eps b n) * (1 + c57_eps b (n + 1))) := by
    rw [hstep_eq, abs_mul, abs_div, abs_of_nonneg hprod_nn, abs_of_pos hden_pos]
    ring
  rw [habs_eq]
  have hnum_nn : 0 ≤ (∏ k ∈ Finset.range n, (1 + c57_eps b k)) *
      |2 * c57_eps b n - c57_eps b (n + 1) + (c57_eps b n) ^ 2| := by positivity
  have hdiv_le : ((∏ k ∈ Finset.range n, (1 + c57_eps b k)) *
      |2 * c57_eps b n - c57_eps b (n + 1) + (c57_eps b n) ^ 2|) /
      ((1 + c57_eps b n) * (1 + c57_eps b (n + 1))) ≤
      2 * ((∏ k ∈ Finset.range n, (1 + c57_eps b k)) *
        |2 * c57_eps b n - c57_eps b (n + 1) + (c57_eps b n) ^ 2|) := by
    rw [div_le_iff₀ hden_pos]
    nlinarith
  linarith

private lemma c58_toy_prod_pow_le_poly (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    {a : ℝ} (ha : 0 ≤ a) {q p : ℕ} (hqp : (q : ℝ) * a < (p : ℝ))
    (hup : ∀ᶠ k : ℕ in Filter.atTop, c57_eps b k ≤ a / ((k : ℝ) + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, (c21_X b n) ^ q ≤ C * ((n : ℝ) + 1) ^ p := by
  have hpow := c58_toy_pow_le_succ_ratio_pow ha hqp
  have hhalf : ∀ᶠ k : ℕ in Filter.atTop, (1 : ℝ) / 2 ≤ 1 + c57_eps b k := by
    have hmem : Set.Ici ((1 : ℝ) / 2) ∈ nhds (1 : ℝ) := Ici_mem_nhds (by norm_num)
    filter_upwards [hlim.eventually hmem] with k hk
    simpa [c57_eps] using hk
  obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.1 (hup.and (hpow.and hhalf))
  have hprod_pos : 0 < ∏ k ∈ Finset.range K0, (1 + c57_eps b k) := by
    refine Finset.prod_pos fun k _ => ?_
    rw [show 1 + c57_eps b k = (b k : ℝ) / (2 : ℝ) ^ (2 ^ k) by simp [c57_eps]]
    exact div_pos (Nat.cast_pos.mpr (hpos k)) (by positivity)
  have hC_pos : 0 < (2 : ℝ) ^ q * (∏ k ∈ Finset.range K0, (1 + c57_eps b k)) ^ q /
      ((K0 : ℝ) + 1) ^ p := by positivity
  refine ⟨(2 : ℝ) ^ q * (∏ k ∈ Finset.range K0, (1 + c57_eps b k)) ^ q /
      ((K0 : ℝ) + 1) ^ p, hC_pos, Filter.eventually_atTop.2 ⟨K0, fun n hn => ?_⟩⟩
  have hXn_nonneg : 0 ≤ c21_X b n := le_of_lt (c21_X_pos b hpos n)
  have hhalf_n : (1 : ℝ) / 2 ≤ 1 + c57_eps b n := (hK0 n hn).2.2
  have hX_le_prod : c21_X b n ≤ 2 * ∏ k ∈ Finset.range n, (1 + c57_eps b k) := by
    have heq := c58_toy_X_mul_one_add_eps_eq_prod b hpos n
    nlinarith
  have hsplit : ∏ k ∈ Finset.range n, (1 + c57_eps b k) =
      (∏ k ∈ Finset.range K0, (1 + c57_eps b k)) *
        ∏ k ∈ Finset.Ico K0 n, (1 + c57_eps b k) := by
    rw [← Finset.prod_range_mul_prod_Ico _ hn]
  have hIco_pow : ∀ m, K0 ≤ m → (∏ k ∈ Finset.Ico K0 m, (1 + c57_eps b k)) ^ q ≤
      (((m : ℝ) + 1) / ((K0 : ℝ) + 1)) ^ p := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simp [div_self (by positivity : ((K0 : ℝ) + 1) ≠ 0)]
    | succ m hm ih =>
      rw [Finset.prod_Ico_succ_top hm, mul_pow]
      have hpos_m : 0 ≤ 1 + c57_eps b m := by linarith [(hK0 m hm).2.2]
      have hstep : (1 + c57_eps b m) ^ q ≤ (((m : ℝ) + 2) / ((m : ℝ) + 1)) ^ p :=
        (pow_le_pow_left₀ hpos_m (by linarith [(hK0 m hm).1]) q).trans (hK0 m hm).2.1
      have hprod_nn : 0 ≤ (∏ k ∈ Finset.Ico K0 m, (1 + c57_eps b k)) ^ q := by
        refine pow_nonneg (Finset.prod_nonneg fun k hk => ?_) q
        linarith [(hK0 k (Finset.mem_Ico.1 hk).1).2.2]
      have hmul := mul_le_mul ih hstep (pow_nonneg hpos_m q) (by positivity)
      refine hmul.trans_eq ?_
      rw [← mul_pow]
      congr 1
      push_cast
      field_simp
      ring
  have hX_pow : (c21_X b n) ^ q ≤
      (2 : ℝ) ^ q * (∏ k ∈ Finset.range K0, (1 + c57_eps b k)) ^ q *
        (((n : ℝ) + 1) / ((K0 : ℝ) + 1)) ^ p := by
    calc (c21_X b n) ^ q
        ≤ (2 * ∏ k ∈ Finset.range n, (1 + c57_eps b k)) ^ q :=
          pow_le_pow_left₀ hXn_nonneg hX_le_prod q
      _ = (2 : ℝ) ^ q * (∏ k ∈ Finset.range K0, (1 + c57_eps b k)) ^ q *
            (∏ k ∈ Finset.Ico K0 n, (1 + c57_eps b k)) ^ q := by
          rw [hsplit, mul_pow, mul_pow, mul_assoc]
      _ ≤ (2 : ℝ) ^ q * (∏ k ∈ Finset.range K0, (1 + c57_eps b k)) ^ q *
            (((n : ℝ) + 1) / ((K0 : ℝ) + 1)) ^ p :=
          mul_le_mul_of_nonneg_left (hIco_pow n hn) (by positivity)
  calc (c21_X b n) ^ q
      ≤ (2 : ℝ) ^ q * (∏ k ∈ Finset.range K0, (1 + c57_eps b k)) ^ q *
          (((n : ℝ) + 1) / ((K0 : ℝ) + 1)) ^ p := hX_pow
    _ = ((2 : ℝ) ^ q * (∏ k ∈ Finset.range K0, (1 + c57_eps b k)) ^ q /
          ((K0 : ℝ) + 1) ^ p) * ((n : ℝ) + 1) ^ p := by
        rw [div_pow]; ring

private lemma c61_eps_drift_bound {e0 e1 M x : ℝ} (hM : 0 ≤ M) (hx : 1 ≤ x)
    (he0 : |e0| ≤ M / x) (he1 : |e1| ≤ M / (x + 1)) :
    |2 * e0 - e1 + e0 ^ 2| ≤ (3 * M + M ^ 2) / x := by
  have hxpos : 0 < x := by linarith
  have he1' : |e1| ≤ M / x :=
    le_trans he1 (div_le_div_of_nonneg_left hM hxpos (by linarith))
  have hsq : |e0| ^ 2 ≤ M ^ 2 / x := by
    calc |e0| ^ 2 ≤ (M / x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) he0 2
      _ = M ^ 2 / (x * x) := by ring
      _ ≤ M ^ 2 / x := div_le_div_of_nonneg_left (sq_nonneg M) hxpos (by nlinarith)
  have h1 : |2 * e0 - e1 + e0 ^ 2| ≤ |2 * e0 - e1| + |e0 ^ 2| := abs_add_le _ _
  have h2 : |2 * e0 - e1| ≤ |2 * e0| + |e1| := by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le (2 * e0) (-e1)
  rw [abs_pow] at h1
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h2
  have hring : 2 * (M / x) + M / x + M ^ 2 / x = (3 * M + M ^ 2) / x := by ring
  linarith

private lemma c61_irrational_of_subharmonic_upper_envelope (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    {c M : ℝ} (hc1 : c < 1) (hM : 0 ≤ M)
    (hub : ∀ᶠ n in Filter.atTop, c57_eps b n ≤ c / ((n : ℝ) + 1))
    (habs : ∀ᶠ n in Filter.atTop, |c57_eps b n| ≤ M / ((n : ℝ) + 1)) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  have ha0 : 0 ≤ max c 0 := le_max_right c 0
  have ha1 : max c 0 < 1 := max_lt hc1 (by norm_num)
  rcases exists_nat_gt (1 / (1 - max c 0)) with ⟨q, hq⟩
  have hq_mul : 1 < (q : ℝ) * (1 - max c 0) := (div_lt_iff₀ (by linarith)).mp hq
  have hq_ge2 : 2 ≤ q := by
    have hq1 : (1 : ℝ) < (q : ℝ) := by nlinarith
    exact_mod_cast (show (1 : ℕ) < q by exact_mod_cast hq1)
  have hqp : (q : ℝ) * max c 0 < ((q - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; linarith
  have hup : ∀ᶠ k : ℕ in Filter.atTop, c57_eps b k ≤ max c 0 / ((k : ℝ) + 1) := by
    filter_upwards [hub] with k hk
    exact le_trans hk (div_le_div_of_nonneg_right (le_max_left c 0) (by positivity))
  rcases c58_toy_prod_pow_le_poly b hpos hlim ha0 hqp hup with ⟨C, hCpos, hXbound⟩
  have habs_succ : ∀ᶠ n in Filter.atTop, |c57_eps b (n + 1)| ≤ M / (((n + 1 : ℕ) : ℝ) + 1) :=
    (Filter.tendsto_add_atTop_nat 1).eventually habs
  have hlim_ub : ∀ᶠ n in Filter.atTop, (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) ≤ 2 :=
    hlim.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 2))
  refine c58_irrational_of_eps_drift_repulsion_fail_io b hpos hlim (fun δ hδ => ?_)
  rcases exists_nat_gt ((2 ^ q * C * (3 * M + M ^ 2) ^ q) / δ ^ q) with ⟨N1, hN1⟩
  refine Filter.Eventually.frequently ?_
  filter_upwards [hXbound, habs, habs_succ, hlim_ub, Filter.eventually_ge_atTop N1] with
      n hXn he0 he1 h2 hn1
  have hfac : 1 + c57_eps b n = (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) := by unfold c57_eps; ring
  have hprod_eq : ∏ k ∈ Finset.range n, (1 + c57_eps b k) = (1 + c57_eps b n) * c21_X b n :=
    (c58_toy_X_mul_one_add_eps_eq_prod b hpos n).symm
  have hXnn : 0 ≤ c21_X b n := (c21_X_pos b hpos n).le
  have hprod_le : ∏ k ∈ Finset.range n, (1 + c57_eps b k) ≤ 2 * c21_X b n := by
    rw [hprod_eq, hfac]; exact mul_le_mul_of_nonneg_right h2 hXnn
  have hprod_pow : (∏ k ∈ Finset.range n, (1 + c57_eps b k)) ^ q ≤
      2 ^ q * C * ((n : ℝ) + 1) ^ (q - 1) := by
    have hnn : 0 ≤ ∏ k ∈ Finset.range n, (1 + c57_eps b k) := by
      rw [hprod_eq, hfac]; exact mul_nonneg (by positivity) hXnn
    calc (∏ k ∈ Finset.range n, (1 + c57_eps b k)) ^ q
        ≤ (2 * c21_X b n) ^ q := pow_le_pow_left₀ hnn hprod_le q
      _ = 2 ^ q * (c21_X b n) ^ q := mul_pow 2 (c21_X b n) q
      _ ≤ 2 ^ q * (C * ((n : ℝ) + 1) ^ (q - 1)) := mul_le_mul_of_nonneg_left hXn (by positivity)
      _ = 2 ^ q * C * ((n : ℝ) + 1) ^ (q - 1) := by ring
  have hdrift : |2 * c57_eps b n - c57_eps b (n + 1) + (c57_eps b n) ^ 2| ≤
      (3 * M + M ^ 2) / ((n : ℝ) + 1) :=
    c61_eps_drift_bound hM (by linarith [Nat.cast_nonneg (α := ℝ) n]) he0
      (by simpa [Nat.cast_add, Nat.cast_one, add_assoc] using he1)
  have hcomb_pow : ((∏ k ∈ Finset.range n, (1 + c57_eps b k)) *
      |2 * c57_eps b n - c57_eps b (n + 1) + (c57_eps b n) ^ 2|) ^ q < δ ^ q := by
    rw [mul_pow]
    have hpow_d : |2 * c57_eps b n - c57_eps b (n + 1) + (c57_eps b n) ^ 2| ^ q ≤
        (3 * M + M ^ 2) ^ q / ((n : ℝ) + 1) ^ q := by
      rw [← div_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hdrift q
    have hmul := mul_le_mul hprod_pow hpow_d (by positivity) (by positivity)
    have hpow_eq : ((n : ℝ) + 1) ^ q = ((n : ℝ) + 1) ^ (q - 1) * ((n : ℝ) + 1) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ q)]
    have hsimp : (2 ^ q * C * ((n : ℝ) + 1) ^ (q - 1)) *
        ((3 * M + M ^ 2) ^ q / ((n : ℝ) + 1) ^ q) =
        (2 ^ q * C * (3 * M + M ^ 2) ^ q) / ((n : ℝ) + 1) := by
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      rw [hpow_eq]; field_simp [hne]
    have hlt : (2 ^ q * C * (3 * M + M ^ 2) ^ q) / ((n : ℝ) + 1) < δ ^ q := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have hN1' := (div_lt_iff₀ (by positivity : (0 : ℝ) < δ ^ q)).mp hN1
      have hNn : (N1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      nlinarith [pow_pos hδ q]
    linarith
  have hlt_delta : (∏ k ∈ Finset.range n, (1 + c57_eps b k)) *
      |2 * c57_eps b n - c57_eps b (n + 1) + (c57_eps b n) ^ 2| < δ := by
    by_contra hge; push Not at hge
    linarith [pow_le_pow_left₀ hδ.le hge q]
  have hD_ge1 : (1 : ℝ) ≤ (c51_D b n : ℝ) := by exact_mod_cast c53_D_pos b hpos n
  nlinarith

private def c63_fwdDiff (f : ℕ → ℝ) (n : ℕ) : ℝ := f (n + 1) - f n

private def c63_fwdDiffZ (f : ℕ → ℤ) (n : ℕ) : ℤ := f (n + 1) - f n

private lemma c63_fwdDiff_mul (f g : ℕ → ℝ) (n : ℕ) :
    c63_fwdDiff (fun k => f k * g k) n =
      f n * c63_fwdDiff g n + c63_fwdDiff f n * g (n + 1) := by
  simp only [c63_fwdDiff]
  ring

private lemma c63_fwdDiff_sum {ι : Type*} (s : Finset ι) (F : ι → ℕ → ℝ) (n : ℕ) :
    c63_fwdDiff (fun k => ∑ i ∈ s, F i k) n = ∑ i ∈ s, c63_fwdDiff (F i) n := by
  simp only [c63_fwdDiff, Finset.sum_sub_distrib]

private lemma c63_fwdDiff_const_mul (c : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    c63_fwdDiff (fun k => c * f k) n = c * c63_fwdDiff f n := by
  simp only [c63_fwdDiff]
  ring

private lemma c63_fwdDiff_shift (f : ℕ → ℝ) (j n : ℕ) :
    c63_fwdDiff (fun k => f (k + j)) n = c63_fwdDiff f (n + j) := by
  simp only [c63_fwdDiff, Nat.add_right_comm]

private lemma c63_fwdDiff_iterate_add (f g : ℕ → ℝ) (d n : ℕ) :
    c63_fwdDiff^[d] (fun k => f k + g k) n = c63_fwdDiff^[d] f n + c63_fwdDiff^[d] g n := by
  induction d generalizing n with
  | zero => simp only [Function.iterate_zero, id_eq]
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : c63_fwdDiff^[d] (fun k => f k + g k) =
        fun k => c63_fwdDiff^[d] f k + c63_fwdDiff^[d] g k := funext ih
    rw [hfun]
    simp only [c63_fwdDiff]
    ring

private lemma c63_fwdDiff_iterate_sub (f g : ℕ → ℝ) (d n : ℕ) :
    c63_fwdDiff^[d] (fun k => f k - g k) n = c63_fwdDiff^[d] f n - c63_fwdDiff^[d] g n := by
  induction d generalizing n with
  | zero => simp only [Function.iterate_zero, id_eq]
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : c63_fwdDiff^[d] (fun k => f k - g k) =
        fun k => c63_fwdDiff^[d] f k - c63_fwdDiff^[d] g k := funext ih
    rw [hfun]
    simp only [c63_fwdDiff]
    ring

private lemma c63_fwdDiff_iterate_const_mul (c : ℝ) (f : ℕ → ℝ) (d n : ℕ) :
    c63_fwdDiff^[d] (fun k => c * f k) n = c * c63_fwdDiff^[d] f n := by
  induction d generalizing n with
  | zero => simp only [Function.iterate_zero, id_eq]
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : c63_fwdDiff^[d] (fun k => c * f k) = fun k => c * c63_fwdDiff^[d] f k := funext ih
    rw [hfun, c63_fwdDiff_const_mul]

private lemma c63_fwdDiffZ_cast (P : ℕ → ℤ) (d n : ℕ) :
    (c63_fwdDiffZ^[d] P n : ℝ) = c63_fwdDiff^[d] (fun k => (P k : ℝ)) n := by
  induction d generalizing n with
  | zero => simp only [Function.iterate_zero, id_eq]
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [c63_fwdDiffZ, c63_fwdDiff, Int.cast_sub, ih]

private lemma c63_fwdDiffZ_dvd_of_dvd_shift (P : ℕ → ℤ) {D : ℤ} {d n : ℕ}
    (hdvd : ∀ k ≤ d, D ∣ P (n + k)) :
    D ∣ c63_fwdDiffZ^[d] P n := by
  induction d generalizing n with
  | zero =>
    simpa only [Function.iterate_zero, id_eq, Nat.add_zero] using hdvd 0 (le_refl 0)
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    simp only [c63_fwdDiffZ]
    refine dvd_sub ?_ ?_
    · refine ih (n := n + 1) ?_
      intro k hk
      have hidx : n + 1 + k = n + (k + 1) := by omega
      rw [hidx]
      exact hdvd (k + 1) (Nat.succ_le_succ hk)
    · refine ih (n := n) ?_
      intro k hk
      exact hdvd k (Nat.le_succ_of_le hk)

private lemma c63_fwdDiff_leibniz (f g : ℕ → ℝ) (d n : ℕ) :
    c63_fwdDiff^[d] (fun k => f k * g k) n =
      ∑ j ∈ Finset.range (d + 1),
        (Nat.choose d j : ℝ) * c63_fwdDiff^[j] f n * c63_fwdDiff^[d - j] g (n + j) := by
  induction d generalizing n with
  | zero =>
    rw [Finset.sum_range_one]
    simp only [Function.iterate_zero, id_eq, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.sub_zero, Nat.add_zero]
  | succ d ih =>
    rw [Function.iterate_succ_apply', (funext ih : c63_fwdDiff^[d] (fun k => f k * g k) = _),
      c63_fwdDiff_sum]
    have hterm : ∀ j ∈ Finset.range (d + 1),
        c63_fwdDiff (fun k => (Nat.choose d j : ℝ) * c63_fwdDiff^[j] f k *
            c63_fwdDiff^[d - j] g (k + j)) n =
          (Nat.choose d j : ℝ) * c63_fwdDiff^[j] f n * c63_fwdDiff^[d + 1 - j] g (n + j) +
          (Nat.choose d j : ℝ) * c63_fwdDiff^[j + 1] f n *
            c63_fwdDiff^[d + 1 - (j + 1)] g (n + (j + 1)) := by
      intro j hj
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub1 : d - j + 1 = d + 1 - j := by omega
      have hsub2 : d - j = d + 1 - (j + 1) := by omega
      have hmul : (fun k => (Nat.choose d j : ℝ) * c63_fwdDiff^[j] f k *
          c63_fwdDiff^[d - j] g (k + j)) = fun k => (Nat.choose d j : ℝ) *
            (c63_fwdDiff^[j] f k * c63_fwdDiff^[d - j] g (k + j)) := by ext k; ring
      rw [hmul, c63_fwdDiff_const_mul, c63_fwdDiff_mul, c63_fwdDiff_shift]
      have hf1 : c63_fwdDiff (c63_fwdDiff^[j] f) n = c63_fwdDiff^[j + 1] f n := by
        rw [Function.iterate_succ_apply']
      have hg1 : c63_fwdDiff (c63_fwdDiff^[d - j] g) (n + j) =
          c63_fwdDiff^[d + 1 - j] g (n + j) := by rw [← hsub1, Function.iterate_succ_apply']
      have hidx : n + 1 + j = n + (j + 1) := by omega
      rw [hf1, hg1, hidx, hsub2]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (f := fun j =>
        (Nat.choose d j : ℝ) * c63_fwdDiff^[j] f n * c63_fwdDiff^[d + 1 - j] g (n + j))]
    rw [Finset.sum_range_succ (f := fun j => (Nat.choose d j : ℝ) *
        c63_fwdDiff^[j + 1] f n * c63_fwdDiff^[d + 1 - (j + 1)] g (n + (j + 1)))]
    rw [Finset.sum_range_succ' (f := fun j => (Nat.choose (d + 1) j : ℝ) *
        c63_fwdDiff^[j] f n * c63_fwdDiff^[d + 1 - j] g (n + j))]
    rw [Finset.sum_range_succ (f := fun j => (Nat.choose (d + 1) (j + 1) : ℝ) *
        c63_fwdDiff^[j + 1] f n * c63_fwdDiff^[d + 1 - (j + 1)] g (n + (j + 1)))]
    have hmid : ∑ j ∈ Finset.range d, (Nat.choose (d + 1) (j + 1) : ℝ) *
          c63_fwdDiff^[j + 1] f n * c63_fwdDiff^[d + 1 - (j + 1)] g (n + (j + 1)) =
        (∑ j ∈ Finset.range d, (Nat.choose d (j + 1) : ℝ) *
          c63_fwdDiff^[j + 1] f n * c63_fwdDiff^[d + 1 - (j + 1)] g (n + (j + 1))) +
        (∑ j ∈ Finset.range d, (Nat.choose d j : ℝ) *
          c63_fwdDiff^[j + 1] f n * c63_fwdDiff^[d + 1 - (j + 1)] g (n + (j + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => by rw [Nat.choose_succ_succ, Nat.cast_add]; ring)
    rw [hmid]; simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one]; ring

private lemma c63_poly_growth_of_fwdDiffZ_eq_zero (P : ℕ → ℤ) {d N0 : ℕ} (hd : 1 ≤ d)
    (hzero : ∀ n, N0 ≤ n → c63_fwdDiffZ^[d] P n = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |(P n : ℝ)| ≤ C * ((n : ℝ) + 1) ^ (d - 1) := by
  induction d generalizing P with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      have hconst : ∀ n, N0 ≤ n → P n = P N0 := by
        intro n hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        clear hn
        induction k with
        | zero => simp only [Nat.add_zero]
        | succ k ihk =>
          have hstep := hzero (N0 + k) (Nat.le_add_right N0 k)
          simp only [Nat.zero_add, Function.iterate_one, c63_fwdDiffZ] at hstep
          rw [← Nat.add_assoc, sub_eq_zero.mp hstep, ihk]
      refine ⟨∑ k ∈ Finset.range (N0 + 1), |(P k : ℝ)|,
        Finset.sum_nonneg (fun k _ => abs_nonneg _), fun n => ?_⟩
      simp only [Nat.zero_add, Nat.sub_self, pow_zero, mul_one]
      by_cases hn : n ≤ N0
      · exact Finset.single_le_sum (f := fun k => |(P k : ℝ)|)
          (fun k _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
      · rw [hconst n (Nat.le_of_not_le hn)]
        exact Finset.single_le_sum (f := fun k => |(P k : ℝ)|)
          (fun k _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self N0))
    | succ d' =>
      have hzeroQ : ∀ n, N0 ≤ n → c63_fwdDiffZ^[d' + 1] (c63_fwdDiffZ P) n = 0 := by
        intro n hn; have h := hzero n hn; rwa [Function.iterate_succ_apply] at h
      obtain ⟨C1, hC1, hQ⟩ := ih (c63_fwdDiffZ P) (Nat.succ_le_succ (Nat.zero_le d')) hzeroQ
      refine ⟨|(P 0 : ℝ)| + C1, add_nonneg (abs_nonneg _) hC1, fun n => ?_⟩
      simp only [Nat.add_sub_cancel]
      have htel : (P n : ℝ) = (P 0 : ℝ) + ∑ k ∈ Finset.range n, (c63_fwdDiffZ P k : ℝ) := by
        induction n with
        | zero => simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        | succ n ihn =>
          rw [Finset.sum_range_succ, ← add_assoc, ← ihn]; simp only [c63_fwdDiffZ, Int.cast_sub]; ring
      have hsum_le : |∑ k ∈ Finset.range n, (c63_fwdDiffZ P k : ℝ)| ≤
          C1 * ((n : ℝ) + 1) ^ (d' + 1) := by
        calc |∑ k ∈ Finset.range n, (c63_fwdDiffZ P k : ℝ)|
            ≤ ∑ k ∈ Finset.range n, |(c63_fwdDiffZ P k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range n, C1 * ((n : ℝ) + 1) ^ d' := Finset.sum_le_sum (fun k hk => by
              have hkn : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by
                exact_mod_cast Nat.add_le_add_right (Nat.le_of_lt (Finset.mem_range.mp hk)) 1
              have hQk := hQ k; simp only [Nat.add_sub_cancel] at hQk
              exact hQk.trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) hkn d') hC1))
          _ = (n : ℝ) * (C1 * ((n : ℝ) + 1) ^ d') := by
              simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ((n : ℝ) + 1) * (C1 * ((n : ℝ) + 1) ^ d') := by
              have hnn : 0 ≤ C1 * ((n : ℝ) + 1) ^ d' := by positivity
              nlinarith
          _ = C1 * ((n : ℝ) + 1) ^ (d' + 1) := by rw [pow_succ]; ring
      have hpow1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (d' + 1) :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hp0 : |(P 0 : ℝ)| ≤ |(P 0 : ℝ)| * ((n : ℝ) + 1) ^ (d' + 1) := by
        nlinarith [abs_nonneg (P 0 : ℝ)]
      calc |(P n : ℝ)|
          = |(P 0 : ℝ) + ∑ k ∈ Finset.range n, (c63_fwdDiffZ P k : ℝ)| := by rw [htel]
        _ ≤ |(P 0 : ℝ)| + |∑ k ∈ Finset.range n, (c63_fwdDiffZ P k : ℝ)| := abs_add_le _ _
        _ ≤ (|(P 0 : ℝ)| + C1) * ((n : ℝ) + 1) ^ (d' + 1) := by linarith

private lemma c63_superpoly_fwdDiff (f : ℕ → ℝ)
    (hf : ∀ K : ℕ, Filter.Tendsto (fun (n : ℕ) => ((n : ℝ) + 1) ^ K * f n) Filter.atTop (nhds 0)) :
    ∀ d K : ℕ, Filter.Tendsto
      (fun (n : ℕ) => ((n : ℝ) + 1) ^ K * c63_fwdDiff^[d] f n) Filter.atTop (nhds 0) := by
  intro d
  induction d with
  | zero =>
    intro K
    simpa only [Function.iterate_zero, id_eq] using hf K
  | succ d ih =>
    intro K
    have h0 := ih K
    have hshift : Filter.Tendsto
        (fun (n : ℕ) => (((n + 1 : ℕ) : ℝ) + 1) ^ K * c63_fwdDiff^[d] f (n + 1))
        Filter.atTop (nhds 0) := (ih K).comp (Filter.tendsto_add_atTop_nat 1)
    have h1 : Filter.Tendsto (fun (n : ℕ) => ((n : ℝ) + 1) ^ K * c63_fwdDiff^[d] f (n + 1))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm
        (a := fun (n : ℕ) => |(((n + 1 : ℕ) : ℝ) + 1) ^ K * c63_fwdDiff^[d] f (n + 1)|) ?_ ?_
      · intro n
        rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ K),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ K)]
        refine mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) K) (abs_nonneg _)
      · simpa only [abs_zero] using hshift.abs
    have hsub := h1.sub h0
    simp only [sub_self] at hsub
    refine hsub.congr (fun n => by rw [Function.iterate_succ_apply', c63_fwdDiff]; ring)

private lemma c63_nat_add_one_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih => rw [pow_succ]; omega

private lemma c63_nat_sq_le_two_pow (n : ℕ) (hn : 4 ≤ n) : n ^ 2 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h4 : 4 ≤ n
    · calc (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 (ih h4)
        _ = 2 ^ (n + 1) := by rw [pow_succ, mul_comm]
    · have : n = 3 := by omega
      subst this; norm_num

private lemma c63_le_two_pow_of_ratio_tendsto_one (P : ℕ → ℕ) (hPpos : ∀ n, 0 < P n)
    (hratio : Filter.Tendsto (fun n => (P (n + 1) : ℝ) / (P n : ℝ)) Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop, (P n : ℝ) ≤ (2 : ℝ) ^ n := by
  have hlt := hratio.eventually (ge_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2))
  rw [Filter.eventually_atTop] at hlt
  obtain ⟨N, hN⟩ := hlt
  have hstep : ∀ m : ℕ, (P (N + m) : ℝ) ≤ (P N : ℝ) * (3 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp only [Nat.add_zero, pow_zero, mul_one, le_refl]
    | succ m ihm =>
      have hk := hN (N + m) (Nat.le_add_right N m)
      have hposm : (0 : ℝ) < (P (N + m) : ℝ) := by exact_mod_cast hPpos (N + m)
      have hmul : (P (N + m + 1) : ℝ) ≤ (3 / 2 : ℝ) * (P (N + m) : ℝ) :=
        (div_le_iff₀ hposm).mp hk
      rw [← Nat.add_assoc, pow_succ]
      nlinarith
  have hpow0 : Filter.Tendsto (fun m : ℕ => ((P N : ℝ) / (2 : ℝ) ^ N) * (3 / 4 : ℝ) ^ m)
      Filter.atTop (nhds 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
    simpa only [mul_zero] using h0.const_mul ((P N : ℝ) / (2 : ℝ) ^ N)
  have hsmall := hpow0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
  rw [Filter.eventually_atTop] at hsmall
  obtain ⟨M, hM⟩ := hsmall
  rw [Filter.eventually_atTop]
  refine ⟨N + M, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N M) hn)
  have hmM : M ≤ m := by omega
  have h1 := hM m hmM
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hbound : (P N : ℝ) * (3 / 2 : ℝ) ^ m ≤ (2 : ℝ) ^ (N + m) := by
    have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt (mul_pos h2N h2m))
    have hlhs : ((P N : ℝ) / (2 : ℝ) ^ N) * (3 / 4 : ℝ) ^ m * ((2 : ℝ) ^ N * (2 : ℝ) ^ m) =
        (P N : ℝ) * (3 / 2 : ℝ) ^ m := by
      have h34 : (3 / 4 : ℝ) ^ m * (2 : ℝ) ^ m = (3 / 2 : ℝ) ^ m := by
        rw [← mul_pow]; congr 1; norm_num
      have h2N_ne : (2 : ℝ) ^ N ≠ 0 := ne_of_gt h2N
      calc ((P N : ℝ) / (2 : ℝ) ^ N) * (3 / 4 : ℝ) ^ m * ((2 : ℝ) ^ N * (2 : ℝ) ^ m)
          = ((P N : ℝ) / (2 : ℝ) ^ N * (2 : ℝ) ^ N) * ((3 / 4 : ℝ) ^ m * (2 : ℝ) ^ m) := by ring
        _ = (P N : ℝ) * (3 / 2 : ℝ) ^ m := by rw [div_mul_cancel₀ _ h2N_ne, h34]
    rw [hlhs, one_mul, ← pow_add] at hmul
    exact hmul
  exact (hstep m).trans hbound

private lemma c63_superpoly_P_succ_div_b (b P : ℕ → ℕ)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    (hP : ∀ᶠ n in Filter.atTop, (P n : ℝ) ≤ (2 : ℝ) ^ n) :
    ∀ K : ℕ, Filter.Tendsto
      (fun (n : ℕ) => ((n : ℝ) + 1) ^ K * ((P (n + 1) : ℝ) / (b n : ℝ)))
      Filter.atTop (nhds 0) := by
  intro K
  have hb_ev := hlim.eventually (le_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hP_ev : ∀ᶠ n in Filter.atTop, (P (n + 1) : ℝ) ≤ (2 : ℝ) ^ (n + 1) :=
    Filter.Tendsto.eventually (Filter.tendsto_add_atTop_nat 1) hP
  have hbound : ∀ᶠ (n : ℕ) in Filter.atTop,
      ‖((n : ℝ) + 1) ^ K * ((P (n + 1) : ℝ) / (b n : ℝ))‖ ≤ (1 / 2 : ℝ) ^ n := by
    filter_upwards [hb_ev, hP_ev, Filter.eventually_ge_atTop (max (K + 4) 4)] with n hbn hPn hn
    have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
    have hnK : K + 4 ≤ n := le_trans (le_max_left _ _) hn
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
    have hb_ge : (2 : ℝ) ^ (2 ^ n) / 2 ≤ (b n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hbn (le_of_lt h2pos)
      rw [div_mul_cancel₀ _ (ne_of_gt h2pos)] at hmul; linarith
    have hb_pos : (0 : ℝ) < (b n : ℝ) := lt_of_lt_of_le (by positivity) hb_ge
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpowK : ((n : ℝ) + 1) ^ K ≤ (2 : ℝ) ^ (K * n) := by
      have hn1 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast c63_nat_add_one_le_two_pow n
      calc ((n : ℝ) + 1) ^ K ≤ ((2 : ℝ) ^ n) ^ K := pow_le_pow_left₀ (by positivity) hn1 K
        _ = (2 : ℝ) ^ (K * n) := by rw [← pow_mul, mul_comm]
    have h2exp : (2 : ℝ) ^ ((K + 1) * n + 2 + n) ≤ (2 : ℝ) ^ (2 ^ n) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by nlinarith [c63_nat_sq_le_two_pow n hn4])
    have hnum : ((n : ℝ) + 1) ^ K * (P (n + 1) : ℝ) ≤ (2 : ℝ) ^ ((K + 1) * n + 1) := by
      calc ((n : ℝ) + 1) ^ K * (P (n + 1) : ℝ)
          ≤ (2 : ℝ) ^ (K * n) * (2 : ℝ) ^ (n + 1) :=
            mul_le_mul hpowK hPn (by positivity) (by positivity)
        _ = (2 : ℝ) ^ ((K + 1) * n + 1) := by rw [← pow_add]; congr 1; ring
    have hdiv : ((n : ℝ) + 1) ^ K * ((P (n + 1) : ℝ) / (b n : ℝ)) ≤
        (2 : ℝ) ^ ((K + 1) * n + 2) / (2 : ℝ) ^ (2 ^ n) := by
      rw [← mul_div_assoc]
      calc ((n : ℝ) + 1) ^ K * (P (n + 1) : ℝ) / (b n : ℝ)
          ≤ (2 : ℝ) ^ ((K + 1) * n + 1) / ((2 : ℝ) ^ (2 ^ n) / 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hb_ge
        _ = (2 : ℝ) ^ ((K + 1) * n + 2) / (2 : ℝ) ^ (2 ^ n) := by
            rw [div_div_eq_mul_div, ← pow_succ]
    refine hdiv.trans ?_
    rw [div_le_iff₀ h2pos, one_div, inv_pow, inv_mul_eq_div,
      le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)]
    rw [← pow_add]
    exact h2exp
  exact squeeze_zero_norm' hbound
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1))

private lemma c63_int_eq_zero_of_dvd_and_abs_lt {D x : ℤ} (hD : 0 < D) (hdvd : D ∣ x)
    (hlt : |(x : ℝ)| < (D : ℝ)) : x = 0 := by
  obtain ⟨m, rfl⟩ := hdvd
  have hm_lt : |(m : ℝ)| < 1 := by
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    rw [Int.cast_mul, abs_mul, abs_of_pos hDpos] at hlt
    nlinarith
  have hm0 : m = 0 := by
    by_contra hne
    have h1r : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    linarith
  rw [hm0, mul_zero]

private lemma c63_tendsto_div_D_zero_of_tendsto_zero (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (f : ℕ → ℝ) (hf : Filter.Tendsto f Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => f n / (c51_D b n : ℝ)) Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm (a := fun n => |f n|) (fun n => ?_)
    (by simpa only [abs_zero] using hf.abs)
  have hD1 : (1 : ℝ) ≤ (c51_D b n : ℝ) := by exact_mod_cast c53_D_pos b hpos n
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hD1)]
  exact div_le_self (abs_nonneg _) hD1

private lemma c63_rat_sum_fwdDiff_P_eq_zero
    (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    (hrat : ¬ Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)))
    {d : ℕ}
    (hdiff : Filter.Tendsto (fun n => c63_fwdDiff^[d] (c21_X b) n / (c51_D b n : ℝ))
      Filter.atTop (nhds 0)) :
    ∃ (P : ℕ → ℕ) (R0 : ℝ), 0 < R0 ∧
      (∀ n, (P n : ℝ) = R0 * c21_X b n + (P (n + 1) : ℝ) / (b n : ℝ)) ∧
      (∀ᶠ n in Filter.atTop, c63_fwdDiffZ^[d] (fun k => (P k : ℤ)) n = 0) ∧
      (∀ K : ℕ, Filter.Tendsto
        (fun (n : ℕ) => ((n : ℝ) + 1) ^ K * ((P (n + 1) : ℝ) / (b n : ℝ)))
        Filter.atTop (nhds 0)) := by
  obtain ⟨u, v, hv, hPpos, hrec, hratio, _, hP_sub⟩ :=
    c52_rat_sum_reduced_P_exists b hpos hlim hrat
  let P : ℕ → ℕ := c5_P b u v
  let R0 : ℝ := (v 0 : ℝ) / 2
  have hR0 : 0 < R0 := by
    have hv0 : (0 : ℝ) < (v 0 : ℝ) := by exact_mod_cast hv 0
    positivity
  have hP_eq : ∀ n, (P n : ℝ) = R0 * c21_X b n + (P (n + 1) : ℝ) / (b n : ℝ) := by
    intro n
    have h := hP_sub n
    dsimp only [P, R0]
    linarith
  have herr_sp := c63_superpoly_P_succ_div_b b P hlim
    (c63_le_two_pow_of_ratio_tendsto_one P hPpos hratio)
  have herr_d0 : Filter.Tendsto
      (fun n => c63_fwdDiff^[d] (fun k => (P (k + 1) : ℝ) / (b k : ℝ)) n)
      Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using c63_superpoly_fwdDiff _ herr_sp d 0
  have herr_div := c63_tendsto_div_D_zero_of_tendsto_zero b hpos _ herr_d0
  have hcomb : Filter.Tendsto
      (fun n => (c63_fwdDiffZ^[d] (fun k => (P k : ℤ)) n : ℝ) / (c51_D b n : ℝ))
      Filter.atTop (nhds 0) := by
    have hlim_sum := (hdiff.const_mul R0).add herr_div
    simp only [mul_zero, add_zero] at hlim_sum
    refine hlim_sum.congr (fun n => ?_)
    have hfun : (fun k => ((P k : ℤ) : ℝ)) =
        fun k => R0 * c21_X b k + (P (k + 1) : ℝ) / (b k : ℝ) := by
      ext k; simp only [Int.cast_natCast, hP_eq k]
    rw [c63_fwdDiffZ_cast, hfun, c63_fwdDiff_iterate_add, c63_fwdDiff_iterate_const_mul]; ring
  have hcomb_abs : Filter.Tendsto
      (fun n => |(c63_fwdDiffZ^[d] (fun k => (P k : ℤ)) n : ℝ) / (c51_D b n : ℝ)|)
      Filter.atTop (nhds 0) := by
    simpa only [abs_zero] using hcomb.abs
  have hzero : ∀ᶠ n in Filter.atTop, c63_fwdDiffZ^[d] (fun k => (P k : ℤ)) n = 0 := by
    filter_upwards [hcomb_abs.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with n hn
    have hDpos : 0 < (c51_D b n : ℤ) := by exact_mod_cast c53_D_pos b hpos n
    have hDposR : (0 : ℝ) < (c51_D b n : ℝ) := by exact_mod_cast c53_D_pos b hpos n
    rw [abs_div, abs_of_pos hDposR, div_lt_one hDposR] at hn
    have hdvd : (c51_D b n : ℤ) ∣ c63_fwdDiffZ^[d] (fun k => (P k : ℤ)) n := by
      refine c63_fwdDiffZ_dvd_of_dvd_shift (fun k => (P k : ℤ)) (fun k _ => ?_)
      exact Int.natCast_dvd_natCast.mpr (dvd_trans (c53_D_dvd_of_le b (Nat.le_add_right n k))
        (c51_D_dvd_G_and_G_eq_gcd_P_RB b P hrec (n + k)).1)
    exact c63_int_eq_zero_of_dvd_and_abs_lt hDpos hdvd (by simpa only [Int.cast_natCast] using hn)
  exact ⟨P, R0, hR0, hP_eq, hzero, herr_sp⟩

private lemma c63_rat_sum_fwdDiff_X_poly_superpoly
    (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    (hrat : ¬ Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)))
    {d : ℕ} (hd : 1 ≤ d)
    (hdiff : Filter.Tendsto (fun n => c63_fwdDiff^[d] (c21_X b) n / (c51_D b n : ℝ))
      Filter.atTop (nhds 0)) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, c21_X b n ≤ C * ((n : ℝ) + 1) ^ (d - 1)) ∧
    (∀ K : ℕ, Filter.Tendsto (fun (n : ℕ) => ((n : ℝ) + 1) ^ K * c63_fwdDiff^[d] (c21_X b) n)
      Filter.atTop (nhds 0)) := by
  obtain ⟨P, R0, hR0, hP_eq, hzero, herr_sp⟩ :=
    c63_rat_sum_fwdDiff_P_eq_zero b hpos hlim hrat hdiff
  rw [Filter.eventually_atTop] at hzero
  obtain ⟨N0, hN0⟩ := hzero
  constructor
  · obtain ⟨C, hC, hPbdd⟩ := c63_poly_growth_of_fwdDiffZ_eq_zero
      (fun k => (P k : ℤ)) hd hN0
    refine ⟨C / R0, div_nonneg hC (le_of_lt hR0), fun n => ?_⟩
    have hX_le : R0 * c21_X b n ≤ (P n : ℝ) := by
      have herr_nn : 0 ≤ (P (n + 1) : ℝ) / (b n : ℝ) := by positivity
      linarith [hP_eq n]
    have h1 : (P n : ℝ) ≤ C * ((n : ℝ) + 1) ^ (d - 1) := by
      have h0 := hPbdd n
      simp only [Int.cast_natCast] at h0
      rwa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (P n))] at h0
    rw [div_mul_eq_mul_div, le_div_iff₀ hR0]
    linarith [mul_comm R0 (c21_X b n)]
  · intro K
    have herr_d := c63_superpoly_fwdDiff
      (fun k => (P (k + 1) : ℝ) / (b k : ℝ)) herr_sp d K
    have hlim_neg : Filter.Tendsto
        (fun (n : ℕ) => -(1 / R0) * (((n : ℝ) + 1) ^ K *
          c63_fwdDiff^[d] (fun k => (P (k + 1) : ℝ) / (b k : ℝ)) n))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using herr_d.const_mul (-(1 / R0))
    refine hlim_neg.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N0] with n hn
    have hzero_n : (c63_fwdDiffZ^[d] (fun k => (P k : ℤ)) n : ℝ) = 0 := by
      exact_mod_cast hN0 n hn
    have hfun : (fun k => ((P k : ℤ) : ℝ)) =
        fun k => R0 * c21_X b k + (P (k + 1) : ℝ) / (b k : ℝ) := by
      ext k; simp only [Int.cast_natCast, hP_eq k]
    rw [c63_fwdDiffZ_cast, hfun, c63_fwdDiff_iterate_add, c63_fwdDiff_iterate_const_mul] at hzero_n
    have hX_eq : c63_fwdDiff^[d] (c21_X b) n =
        -(1 / R0) * c63_fwdDiff^[d] (fun k => (P (k + 1) : ℝ) / (b k : ℝ)) n := by
      have hR0_ne : R0 ≠ 0 := ne_of_gt hR0
      apply mul_left_cancel₀ hR0_ne
      calc R0 * c63_fwdDiff^[d] (c21_X b) n
          = -c63_fwdDiff^[d] (fun k => (P (k + 1) : ℝ) / (b k : ℝ)) n := by linarith
        _ = R0 * (-(1 / R0) * c63_fwdDiff^[d] (fun k => (P (k + 1) : ℝ) / (b k : ℝ)) n) := by
            field_simp
    rw [hX_eq]; ring

private lemma c63_irrational_of_fwdDiff_not_poly
    (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    {d : ℕ} (hd : 1 ≤ d)
    (hdiff : Filter.Tendsto (fun n => c63_fwdDiff^[d] (c21_X b) n) Filter.atTop (nhds 0))
    (hgrow : ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, c21_X b n ≤ C * ((n : ℝ) + 1) ^ (d - 1)) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  by_contra hrat
  exact hgrow (c63_rat_sum_fwdDiff_X_poly_superpoly b hpos hlim hrat hd
    (c63_tendsto_div_D_zero_of_tendsto_zero b hpos _ hdiff)).1

private lemma c63_irrational_of_fwdDiff_not_superpoly
    (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    {d : ℕ} (hd : 1 ≤ d)
    (hdiff : Filter.Tendsto (fun n => c63_fwdDiff^[d] (c21_X b) n) Filter.atTop (nhds 0))
    (hres : ∃ K : ℕ, ¬ Filter.Tendsto
      (fun (n : ℕ) => ((n : ℝ) + 1) ^ K * c63_fwdDiff^[d] (c21_X b) n) Filter.atTop (nhds 0)) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  by_contra hrat
  obtain ⟨K, hK⟩ := hres
  exact hK ((c63_rat_sum_fwdDiff_X_poly_superpoly b hpos hlim hrat hd
    (c63_tendsto_div_D_zero_of_tendsto_zero b hpos _ hdiff)).2 K)

private noncomputable def c63_poch (c : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.range n, (1 + c / ((k : ℝ) + 1))

private lemma c63_poch_succ (c : ℝ) (n : ℕ) :
    c63_poch c (n + 1) = c63_poch c n * (1 + c / ((n : ℝ) + 1)) := by
  simp only [c63_poch, Finset.prod_range_succ]

private lemma c63_poch_pos {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : 0 < c63_poch c n := by
  unfold c63_poch
  exact Finset.prod_pos (fun k _ => by positivity)

private lemma c63_poch_mono {c : ℝ} (hc : 0 ≤ c) {m n : ℕ} (hmn : m ≤ n) :
    c63_poch c m ≤ c63_poch c n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => simp only [Nat.add_zero, le_refl]
  | succ k ih =>
    have hstep : c63_poch c (m + k) ≤ c63_poch c (m + k + 1) := by
      rw [c63_poch_succ]
      have hnn : (0 : ℝ) ≤ c / (((m + k : ℕ) : ℝ) + 1) := by positivity
      have hpos := c63_poch_pos hc (m + k)
      nlinarith
    have heq : m + (k + 1) = m + k + 1 := by omega
    rw [heq]
    exact ih.trans hstep

private lemma c63_fwdDiff_poch (c : ℝ) (d n : ℕ) :
    c63_fwdDiff^[d] (c63_poch c) n =
      (∏ j ∈ Finset.range d, (c - (j : ℝ)) / ((n : ℝ) + 1 + (j : ℝ))) * c63_poch c n := by
  induction d generalizing n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, Finset.range_zero, Finset.prod_empty, one_mul]
  | succ d ih =>
    rw [Function.iterate_succ_apply', (funext ih : c63_fwdDiff^[d] (c63_poch c) = _)]
    simp only [c63_fwdDiff, c63_poch_succ]
    have hshift : (∏ j ∈ Finset.range d, (c - (j : ℝ)) / (((n + 1 : ℕ) : ℝ) + 1 + (j : ℝ))) *
        (1 + c / ((n : ℝ) + 1)) =
        (((n : ℝ) + 1 + c) * ∏ j ∈ Finset.range d, (c - (j : ℝ))) /
        ∏ j ∈ Finset.range (d + 1), ((n : ℝ) + 1 + (j : ℝ)) := by
      rw [Finset.prod_div_distrib, Finset.prod_range_succ']
      have hden : ∏ j ∈ Finset.range d, ((n : ℝ) + 1 + ((j + 1 : ℕ) : ℝ)) =
          ∏ j ∈ Finset.range d, (((n + 1 : ℕ) : ℝ) + 1 + (j : ℝ)) := by
        refine Finset.prod_congr rfl (fun j _ => by push_cast; ring)
      have hden0 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hden1 : (∏ j ∈ Finset.range d, (((n + 1 : ℕ) : ℝ) + 1 + (j : ℝ))) ≠ 0 :=
        ne_of_gt (Finset.prod_pos (fun j _ => by positivity))
      rw [hden]
      simp only [Nat.cast_zero, add_zero]
      field_simp
    have hcur : ∏ j ∈ Finset.range d, (c - (j : ℝ)) / ((n : ℝ) + 1 + (j : ℝ)) =
        (((n : ℝ) + 1 + (d : ℝ)) * ∏ j ∈ Finset.range d, (c - (j : ℝ))) /
        ∏ j ∈ Finset.range (d + 1), ((n : ℝ) + 1 + (j : ℝ)) := by
      rw [Finset.prod_div_distrib, Finset.prod_range_succ]
      have hden0 : ((n : ℝ) + 1 + (d : ℝ)) ≠ 0 := by positivity
      have hden1 : (∏ j ∈ Finset.range d, ((n : ℝ) + 1 + (j : ℝ))) ≠ 0 :=
        ne_of_gt (Finset.prod_pos (fun j _ => by positivity))
      field_simp
    calc (∏ j ∈ Finset.range d, (c - (j : ℝ)) / (((n + 1 : ℕ) : ℝ) + 1 + (j : ℝ))) *
          (c63_poch c n * (1 + c / ((n : ℝ) + 1))) -
          (∏ j ∈ Finset.range d, (c - (j : ℝ)) / ((n : ℝ) + 1 + (j : ℝ))) * c63_poch c n
        = ((∏ j ∈ Finset.range d, (c - (j : ℝ)) / (((n + 1 : ℕ) : ℝ) + 1 + (j : ℝ))) *
            (1 + c / ((n : ℝ) + 1)) -
            ∏ j ∈ Finset.range d, (c - (j : ℝ)) / ((n : ℝ) + 1 + (j : ℝ))) * c63_poch c n := by
          ring
      _ = ((((n : ℝ) + 1 + c) * ∏ j ∈ Finset.range d, (c - (j : ℝ))) /
            ∏ j ∈ Finset.range (d + 1), ((n : ℝ) + 1 + (j : ℝ)) -
            (((n : ℝ) + 1 + (d : ℝ)) * ∏ j ∈ Finset.range d, (c - (j : ℝ))) /
            ∏ j ∈ Finset.range (d + 1), ((n : ℝ) + 1 + (j : ℝ))) * c63_poch c n := by
          rw [hshift, hcur]
      _ = ((∏ j ∈ Finset.range d, (c - (j : ℝ))) * (c - (d : ℝ)) /
            ∏ j ∈ Finset.range (d + 1), ((n : ℝ) + 1 + (j : ℝ))) * c63_poch c n := by
          rw [← sub_div]; congr 2; ring
      _ = (∏ j ∈ Finset.range (d + 1), (c - (j : ℝ)) / ((n : ℝ) + 1 + (j : ℝ))) *
          c63_poch c n := by
          rw [Finset.prod_div_distrib, Finset.prod_range_succ, Finset.prod_range_succ]

private lemma c63_fwdDiff_inv_shift {c : ℝ} (hc : 0 ≤ c) (d n : ℕ) :
    c63_fwdDiff^[d] (fun k => 1 / ((k : ℝ) + 1 + c)) n =
      ((-1 : ℝ) ^ d * (Nat.factorial d : ℝ)) /
        ∏ i ∈ Finset.range (d + 1), ((n : ℝ) + 1 + (i : ℝ) + c) := by
  induction d generalizing n with
  | zero =>
    rw [Finset.prod_range_one]
    simp only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, Nat.cast_zero, add_zero]
  | succ d ih =>
    rw [Function.iterate_succ_apply', (funext ih : c63_fwdDiff^[d] _ = _)]
    simp only [c63_fwdDiff]
    have hden1 : (∏ i ∈ Finset.range (d + 1), (((n + 1 : ℕ) : ℝ) + 1 + (i : ℝ) + c)) ≠ 0 :=
      ne_of_gt (Finset.prod_pos (fun i _ => by positivity))
    have hden2 : (∏ i ∈ Finset.range (d + 1), ((n : ℝ) + 1 + (i : ℝ) + c)) ≠ 0 :=
      ne_of_gt (Finset.prod_pos (fun i _ => by positivity))
    have hprod_s : ∏ i ∈ Finset.range (d + 2), ((n : ℝ) + 1 + (i : ℝ) + c) =
        (∏ i ∈ Finset.range (d + 1), (((n + 1 : ℕ) : ℝ) + 1 + (i : ℝ) + c)) *
          ((n : ℝ) + 1 + c) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, add_zero]
      congr 1
      refine Finset.prod_congr rfl (fun i _ => by push_cast; ring)
    have hprod_e : ∏ i ∈ Finset.range (d + 2), ((n : ℝ) + 1 + (i : ℝ) + c) =
        (∏ i ∈ Finset.range (d + 1), ((n : ℝ) + 1 + (i : ℝ) + c)) *
          ((n : ℝ) + 1 + ((d + 1 : ℕ) : ℝ) + c) := by
      rw [Finset.prod_range_succ]
    have h1 : ((-1 : ℝ) ^ d * (Nat.factorial d : ℝ)) /
        ∏ i ∈ Finset.range (d + 1), (((n + 1 : ℕ) : ℝ) + 1 + (i : ℝ) + c) =
        ((-1 : ℝ) ^ d * (Nat.factorial d : ℝ) * ((n : ℝ) + 1 + c)) /
          ∏ i ∈ Finset.range (d + 2), ((n : ℝ) + 1 + (i : ℝ) + c) := by
      rw [hprod_s]
      have hne : ((n : ℝ) + 1 + c) ≠ 0 := by positivity
      field_simp
    have h2 : ((-1 : ℝ) ^ d * (Nat.factorial d : ℝ)) /
        ∏ i ∈ Finset.range (d + 1), ((n : ℝ) + 1 + (i : ℝ) + c) =
        ((-1 : ℝ) ^ d * (Nat.factorial d : ℝ) * ((n : ℝ) + 1 + ((d + 1 : ℕ) : ℝ) + c)) /
          ∏ i ∈ Finset.range (d + 2), ((n : ℝ) + 1 + (i : ℝ) + c) := by
      rw [hprod_e]
      have hne : ((n : ℝ) + 1 + ((d + 1 : ℕ) : ℝ) + c) ≠ 0 := by positivity
      field_simp
    rw [h1, h2, ← sub_div]
    congr 1
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring

private lemma c63_succ_ratio_pow_le_pow {a : ℝ} (ha : 0 ≤ a) {q p : ℕ}
    (hqp : (p : ℝ) < (q : ℝ) * a) :
    ∀ᶠ k : ℕ in Filter.atTop,
      (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ p ≤ (1 + a / ((k : ℝ) + 1)) ^ q := by
  have hgap : 0 < (q : ℝ) * a - (p : ℝ) := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((p : ℝ) * (q : ℝ) * a / ((q : ℝ) * a - (p : ℝ)))
  rw [Filter.eventually_atTop]
  refine ⟨max N (p + 1), fun k hk => ?_⟩
  have hkN : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hk
  have hkp : (p : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hk
  set x : ℝ := 1 / ((k : ℝ) + 1)
  have hx_pos : 0 < x := by positivity
  have hpx_lt : (p : ℝ) * x < 1 := by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [mul_one_div, div_lt_one hk1]
    linarith
  have h1m_pos : 0 < 1 - (p : ℝ) * x := by linarith
  have hratio : ((k : ℝ) + 2) / ((k : ℝ) + 1) = 1 + x := by
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [x]; field_simp; ring
  rw [hratio]
  have h_le_exp : (1 + x) ^ p ≤ Real.exp ((p : ℝ) * x) := by
    calc (1 + x) ^ p ≤ (Real.exp x) ^ p :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp x]) p
      _ = Real.exp ((p : ℝ) * x) := by rw [← Real.exp_nat_mul]
  have h_exp_le : Real.exp ((p : ℝ) * x) ≤ 1 / (1 - (p : ℝ) * x) := by
    rw [le_div_iff₀ h1m_pos]
    calc Real.exp ((p : ℝ) * x) * (1 - (p : ℝ) * x)
        ≤ Real.exp ((p : ℝ) * x) * Real.exp (-(p : ℝ) * x) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(p : ℝ) * x)])
            (le_of_lt (Real.exp_pos _))
      _ = 1 := by
          rw [← Real.exp_add]
          have h0 : (p : ℝ) * x + -(p : ℝ) * x = 0 := by ring
          rw [h0, Real.exp_zero]
  have h_inv_le : 1 / (1 - (p : ℝ) * x) ≤ 1 + (q : ℝ) * a * x := by
    rw [div_le_iff₀ h1m_pos]
    have hxk : (p : ℝ) * (q : ℝ) * a * x ≤ (q : ℝ) * a - (p : ℝ) := by
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hNlt : (p : ℝ) * (q : ℝ) * a / ((q : ℝ) * a - (p : ℝ)) < (k : ℝ) + 1 := by linarith
      have hmul := (div_lt_iff₀ hgap).mp hNlt
      dsimp only [x]
      rw [mul_one_div, div_le_iff₀ hk1]
      linarith
    have hmul2 : (p : ℝ) * (q : ℝ) * a * x ^ 2 ≤ ((q : ℝ) * a - (p : ℝ)) * x := by
      have := mul_le_mul_of_nonneg_right hxk (le_of_lt hx_pos)
      linarith [sq x]
    nlinarith
  have h_bern : 1 + (q : ℝ) * a * x ≤ (1 + a / ((k : ℝ) + 1)) ^ q := by
    have hnn : (0 : ℝ) ≤ a / ((k : ℝ) + 1) := by positivity
    have h1 := one_add_mul_le_pow (a := a / ((k : ℝ) + 1)) (by linarith) q
    have hax : (q : ℝ) * a * x = (q : ℝ) * (a / ((k : ℝ) + 1)) := by dsimp only [x]; ring
    linarith
  exact h_le_exp.trans (h_exp_le.trans (h_inv_le.trans h_bern))

private lemma c63_poly_le_poch_pow {a : ℝ} (ha : 0 ≤ a) {q p : ℕ}
    (hqp : (p : ℝ) < (q : ℝ) * a) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, C * ((n : ℝ) + 1) ^ p ≤ (c63_poch a n) ^ q := by
  have hev := c63_succ_ratio_pow_le_pow ha hqp
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have htail : ∀ m : ℕ, (((N + m : ℕ) : ℝ) + 1) ^ p / ((N : ℝ) + 1) ^ p ≤
      (c63_poch a (N + m)) ^ q / (c63_poch a N) ^ q := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.add_zero]
      rw [div_self (by positivity), div_self (ne_of_gt (pow_pos (c63_poch_pos ha N) q))]
    | succ m ihm =>
      have hk := hN (N + m) (Nat.le_add_right N m)
      have hpos_m : (0 : ℝ) < (((N + m : ℕ) : ℝ) + 1) ^ p := by positivity
      have hpos_N : (0 : ℝ) < ((N : ℝ) + 1) ^ p := by positivity
      have hstep_l : (((N + (m + 1) : ℕ) : ℝ) + 1) ^ p / ((N : ℝ) + 1) ^ p =
          ((((N + m : ℕ) : ℝ) + 2) / (((N + m : ℕ) : ℝ) + 1)) ^ p *
          ((((N + m : ℕ) : ℝ) + 1) ^ p / ((N : ℝ) + 1) ^ p) := by
        rw [div_pow]
        have heq : (((N + (m + 1) : ℕ) : ℝ) + 1) = (((N + m : ℕ) : ℝ) + 2) := by push_cast; ring
        rw [heq]; field_simp
      have hstep_r : (c63_poch a (N + (m + 1))) ^ q / (c63_poch a N) ^ q =
          (1 + a / (((N + m : ℕ) : ℝ) + 1)) ^ q *
          ((c63_poch a (N + m)) ^ q / (c63_poch a N) ^ q) := by
        have heq : N + (m + 1) = (N + m) + 1 := by omega
        rw [heq, c63_poch_succ, mul_pow]; ring
      rw [hstep_l, hstep_r]
      exact mul_le_mul hk ihm (by positivity) (by positivity)
  let C1 : ℝ := (c63_poch a N) ^ q / ((N : ℝ) + 1) ^ p
  have hC1 : 0 < C1 := div_pos (pow_pos (c63_poch_pos ha N) q) (by positivity)
  have hne_range : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  have hfin : ∃ C0 : ℝ, 0 < C0 ∧ ∀ n ≤ N, C0 * ((n : ℝ) + 1) ^ p ≤ (c63_poch a n) ^ q := by
    refine ⟨(Finset.range (N + 1)).inf' hne_range
        (fun k => (c63_poch a k) ^ q / ((k : ℝ) + 1) ^ p), ?_, ?_⟩
    · rw [Finset.lt_inf'_iff]
      intro k _
      exact div_pos (pow_pos (c63_poch_pos ha k) q) (by positivity)
    · intro n hn
      have hle : (Finset.range (N + 1)).inf' hne_range
          (fun k => (c63_poch a k) ^ q / ((k : ℝ) + 1) ^ p) ≤
          (c63_poch a n) ^ q / ((n : ℝ) + 1) ^ p :=
        Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
      exact (le_div_iff₀ (by positivity)).mp hle
  obtain ⟨C0, hC0, hfin_le⟩ := hfin
  refine ⟨min C0 C1, lt_min hC0 hC1, fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact (mul_le_mul_of_nonneg_right (min_le_left C0 C1) (by positivity)).trans (hfin_le n hn)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hn)
    have h1 := htail m
    have hpos_N : (0 : ℝ) < ((N : ℝ) + 1) ^ p := by positivity
    have hpos_pN : (0 : ℝ) < (c63_poch a N) ^ q := pow_pos (c63_poch_pos ha N) q
    have hC1_le : C1 * (((N + m : ℕ) : ℝ) + 1) ^ p ≤ (c63_poch a (N + m)) ^ q := by
      dsimp only [C1]
      rw [div_le_div_iff₀ hpos_N hpos_pN] at h1
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos_N]
      linarith
    exact (mul_le_mul_of_nonneg_right (min_le_right C0 C1) (by positivity)).trans hC1_le

private lemma c63_fwdDiff_abs_le_two_pow (f : ℕ → ℝ) (d n : ℕ) {M : ℝ}
    (hM : ∀ k ≤ d, |f (n + k)| ≤ M) :
    |c63_fwdDiff^[d] f n| ≤ (2 : ℝ) ^ d * M := by
  induction d generalizing n with
  | zero =>
    simpa only [Function.iterate_zero, id_eq, pow_zero, one_mul, Nat.add_zero] using
      hM 0 (le_refl 0)
  | succ d ih =>
    rw [Function.iterate_succ_apply', c63_fwdDiff]
    have h1 : |c63_fwdDiff^[d] f (n + 1)| ≤ (2 : ℝ) ^ d * M :=
      ih (n + 1) (fun k hk => by
        have hidx : n + 1 + k = n + (k + 1) := by omega
        rw [hidx]; exact hM (k + 1) (Nat.succ_le_succ hk))
    have h0 : |c63_fwdDiff^[d] f n| ≤ (2 : ℝ) ^ d * M :=
      ih n (fun k hk => hM k (Nat.le_succ_of_le hk))
    calc |c63_fwdDiff^[d] f (n + 1) - c63_fwdDiff^[d] f n|
        ≤ |c63_fwdDiff^[d] f (n + 1)| + |c63_fwdDiff^[d] f n| := abs_sub _ _
      _ ≤ (2 : ℝ) ^ d * M + (2 : ℝ) ^ d * M := add_le_add h1 h0
      _ = (2 : ℝ) ^ (d + 1) * M := by rw [pow_succ]; ring

private lemma c63_fwdDiff_inv_shift_abs_le {c : ℝ} (hc : 0 ≤ c) (d n : ℕ) :
    |c63_fwdDiff^[d] (fun k => 1 / ((k : ℝ) + 1 + c)) n| ≤
      (Nat.factorial d : ℝ) / ((n : ℝ) + 1) ^ (d + 1) := by
  rw [c63_fwdDiff_inv_shift hc d n, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.factorial d)),
    abs_of_pos (Finset.prod_pos (fun i _ => by positivity))]
  refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) ?_
  have hpow : ((n : ℝ) + 1) ^ (d + 1) = ∏ _i ∈ Finset.range (d + 1), ((n : ℝ) + 1) := by
    simp only [Finset.prod_const, Finset.card_range]
  rw [hpow]
  clear hpow
  generalize hm : d + 1 = m
  clear hm
  induction m with
  | zero => simp only [Finset.range_zero, Finset.prod_empty, le_refl]
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    refine mul_le_mul ih (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
      (Finset.prod_nonneg (fun i _ => by positivity))

private noncomputable def c63_X0 (c : ℝ) (n : ℕ) : ℝ :=
  c63_poch c n / (1 + c / ((n : ℝ) + 1))

private lemma c63_X0_pos {c : ℝ} (hc : 0 ≤ c) (n : ℕ) : 0 < c63_X0 c n := by
  unfold c63_X0
  exact div_pos (c63_poch_pos hc n) (by positivity)

private lemma c63_X0_eq_sub {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    c63_X0 c n = c63_poch c n - c * (c63_poch c n * (1 / ((n : ℝ) + 1 + c))) := by
  unfold c63_X0
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 1 + c ≠ 0 := by positivity
  have hden : 1 + c / ((n : ℝ) + 1) = ((n : ℝ) + 1 + c) / ((n : ℝ) + 1) := by
    rw [add_div, div_self h1]
  rw [hden, div_div_eq_mul_div, div_eq_iff h2, sub_mul, mul_assoc, mul_assoc,
    div_mul_cancel₀ _ h2]
  ring

private lemma c64_poch_add_le {c : ℝ} (hc : 0 ≤ c) (n k : ℕ) :
    c63_poch c (n + k) ≤ (1 + c) ^ k * c63_poch c n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, c63_poch_succ, pow_succ]
    have hden : (1 : ℝ) ≤ ((n + k : ℕ) : ℝ) + 1 := by
      have : (0 : ℝ) ≤ ((n + k : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hdiv : c / (((n + k : ℕ) : ℝ) + 1) ≤ c := div_le_self hc hden
    have hfac : 1 + c / (((n + k : ℕ) : ℝ) + 1) ≤ 1 + c := by linarith
    have hpos : 0 ≤ c63_poch c (n + k) := (c63_poch_pos hc (n + k)).le
    have h1c : 0 ≤ 1 + c := by linarith
    calc
      c63_poch c (n + k) * (1 + c / (((n + k : ℕ) : ℝ) + 1))
          ≤ c63_poch c (n + k) * (1 + c) := mul_le_mul_of_nonneg_left hfac hpos
      _ ≤ ((1 + c) ^ k * c63_poch c n) * (1 + c) := mul_le_mul_of_nonneg_right ih h1c
      _ = (1 + c) ^ k * (1 + c) * c63_poch c n := by ring

private lemma c64_sum_inv_sq_succ_le (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by linarith
    have hstep : (1 : ℝ) / ((n : ℝ) + 2) ^ 2 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := by
      rw [div_sub_div _ _ h1.ne' h2.ne']
      have hmul : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2) := mul_pos h1 h2
      rw [div_le_div_iff₀ (sq_pos_of_pos h2) hmul]
      nlinarith
    have hcast : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    linarith

private lemma c64_sum_inv_sq_le_two (n : ℕ) :
    ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 := by
  cases n with
  | zero => norm_num
  | succ n =>
    have h1 := c64_sum_inv_sq_succ_le n
    have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      exact div_nonneg zero_le_one (by linarith)
    linarith

private lemma c64_fwdDiff_poch_abs_le {c : ℝ} (hc : 0 ≤ c) (d n : ℕ) :
    |c63_fwdDiff^[d] (c63_poch c) n| ≤
      (∏ j ∈ Finset.range d, (c + (j : ℝ))) * c63_poch c n / ((n : ℝ) + 1) ^ d := by
  rw [c63_fwdDiff_poch, abs_mul, abs_of_pos (c63_poch_pos hc n), Finset.abs_prod]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hprod : ∀ m : ℕ,
      ∏ j ∈ Finset.range m, |(c - (j : ℝ)) / ((n : ℝ) + 1 + (j : ℝ))| ≤
        ∏ j ∈ Finset.range m, (c + (j : ℝ)) / ((n : ℝ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hden_pos : (0 : ℝ) < (n : ℝ) + 1 + (m : ℝ) := by linarith
      have hstep : |(c - (m : ℝ)) / ((n : ℝ) + 1 + (m : ℝ))| ≤ (c + (m : ℝ)) / ((n : ℝ) + 1) := by
        rw [abs_div, abs_of_pos hden_pos]
        have hnum : |c - (m : ℝ)| ≤ c + (m : ℝ) := by
          calc
            |c - (m : ℝ)| ≤ |c| + |(m : ℝ)| := abs_sub c (m : ℝ)
            _ = c + (m : ℝ) := by rw [abs_of_nonneg hc, abs_of_nonneg hm]
        exact div_le_div₀ (by linarith) hnum hn1 (by linarith)
      have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.range m, |(c - (j : ℝ)) / ((n : ℝ) + 1 + (j : ℝ))| :=
        Finset.prod_nonneg (fun j _ => abs_nonneg _)
      exact mul_le_mul ih hstep (abs_nonneg _)
        (hprod_nonneg.trans ih)
  have hprod_d := hprod d
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range] at hprod_d
  calc
    (∏ j ∈ Finset.range d, |(c - (j : ℝ)) / ((n : ℝ) + 1 + (j : ℝ))|) * c63_poch c n
        ≤ ((∏ j ∈ Finset.range d, (c + (j : ℝ))) / ((n : ℝ) + 1) ^ d) * c63_poch c n :=
      mul_le_mul_of_nonneg_right hprod_d (c63_poch_pos hc n).le
    _ = (∏ j ∈ Finset.range d, (c + (j : ℝ))) * c63_poch c n / ((n : ℝ) + 1) ^ d := by ring

private lemma c64_poch_pow_le_poly {c : ℝ} (hc : 0 ≤ c) {q p : ℕ} (hqp : (q : ℝ) * c < (p : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (c63_poch c n) ^ q ≤ C * ((n : ℝ) + 1) ^ p := by
  have hev := c58_toy_pow_le_succ_ratio_pow hc hqp
  rw [Filter.eventually_atTop] at hev
  rcases hev with ⟨N, hN⟩
  refine ⟨(c63_poch c N) ^ q, pow_pos (c63_poch_pos hc N) q, fun n => ?_⟩
  by_cases hle : n ≤ N
  · have h1 : c63_poch c n ≤ c63_poch c N := c63_poch_mono hc hle
    have h2 : (c63_poch c n) ^ q ≤ (c63_poch c N) ^ q :=
      pow_le_pow_left₀ (c63_poch_pos hc n).le h1 q
    have h3 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ p := by
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      exact one_le_pow₀ this
    nlinarith [pow_nonneg (c63_poch_pos hc N).le q]
  · have hge : N ≤ n := Nat.le_of_not_le hle
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hstep : ∀ k : ℕ,
        (c63_poch c (N + k)) ^ q / (((N + k : ℕ) : ℝ) + 1) ^ p ≤
          (c63_poch c N) ^ q / ((N : ℝ) + 1) ^ p := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hk : (1 + c / (((N + k : ℕ) : ℝ) + 1)) ^ q ≤
            ((((N + k : ℕ) : ℝ) + 2) / (((N + k : ℕ) : ℝ) + 1)) ^ p :=
          hN (N + k) (Nat.le_add_right N k)
        have h1 : (0 : ℝ) < ((N + k : ℕ) : ℝ) + 1 := by
          have : (0 : ℝ) ≤ ((N + k : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
        have h2 : (0 : ℝ) < ((N + k : ℕ) : ℝ) + 2 := by linarith
        have hcast : (((N + k + 1 : ℕ) : ℝ) + 1) = ((N + k : ℕ) : ℝ) + 2 := by
          push_cast; ring
        rw [← Nat.add_assoc, c63_poch_succ, mul_pow, hcast]
        have hnum : (c63_poch c (N + k)) ^ q * (1 + c / (((N + k : ℕ) : ℝ) + 1)) ^ q ≤
            (c63_poch c (N + k)) ^ q * ((((N + k : ℕ) : ℝ) + 2) / (((N + k : ℕ) : ℝ) + 1)) ^ p :=
          mul_le_mul_of_nonneg_left hk (pow_nonneg (c63_poch_pos hc (N + k)).le q)
        have hdiv : (c63_poch c (N + k)) ^ q * (1 + c / (((N + k : ℕ) : ℝ) + 1)) ^ q /
              (((N + k : ℕ) : ℝ) + 2) ^ p ≤
            (c63_poch c (N + k)) ^ q / (((N + k : ℕ) : ℝ) + 1) ^ p := by
          rw [div_pow] at hnum
          have h2p : (0 : ℝ) < (((N + k : ℕ) : ℝ) + 2) ^ p := pow_pos h2 p
          calc
            (c63_poch c (N + k)) ^ q * (1 + c / (((N + k : ℕ) : ℝ) + 1)) ^ q /
                (((N + k : ℕ) : ℝ) + 2) ^ p
                ≤ (c63_poch c (N + k)) ^ q *
                    ((((N + k : ℕ) : ℝ) + 2) ^ p / (((N + k : ℕ) : ℝ) + 1) ^ p) /
                    (((N + k : ℕ) : ℝ) + 2) ^ p :=
              div_le_div_of_nonneg_right hnum h2p.le
            _ = (c63_poch c (N + k)) ^ q / (((N + k : ℕ) : ℝ) + 1) ^ p := by
              field_simp [h2p.ne']
        exact hdiv.trans ih
    have hm := hstep m
    have hNm : (0 : ℝ) < (((N + m : ℕ) : ℝ) + 1) ^ p := by
      have : (0 : ℝ) < ((N + m : ℕ) : ℝ) + 1 := by
        have : (0 : ℝ) ≤ ((N + m : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
      exact pow_pos this p
    have hN1 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ p := by
      have : (1 : ℝ) ≤ (N : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        linarith
      exact one_le_pow₀ this
    have hleC : (c63_poch c N) ^ q / ((N : ℝ) + 1) ^ p ≤ (c63_poch c N) ^ q :=
      div_le_self (pow_nonneg (c63_poch_pos hc N).le q) hN1
    exact (div_le_iff₀ hNm).mp (hm.trans hleC)

private lemma c64_fwdDiff_X0_abs_le {c : ℝ} (hc : 0 ≤ c) (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |c63_fwdDiff^[d] (c63_X0 c) n| ≤ C * c63_poch c n / ((n : ℝ) + 1) ^ d := by
  let P : ℕ → ℝ := fun k => ∏ j ∈ Finset.range k, (c + (j : ℝ))
  have hP_nonneg : ∀ k, 0 ≤ P k := fun k =>
    Finset.prod_nonneg (fun j _ => by
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      linarith)
  let C1 : ℝ := ∑ j ∈ Finset.range (d + 1),
      (Nat.choose d j : ℝ) * P j * ((d - j).factorial : ℝ)
  have hC1_nonneg : 0 ≤ C1 := Finset.sum_nonneg (fun j _ => by
    have h1 : (0 : ℝ) ≤ (Nat.choose d j : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ P j := hP_nonneg j
    have h3 : (0 : ℝ) ≤ ((d - j).factorial : ℝ) := Nat.cast_nonneg _
    exact mul_nonneg (mul_nonneg h1 h2) h3)
  refine ⟨P d + c * C1, by linarith [hP_nonneg d, mul_nonneg hc hC1_nonneg], fun n => ?_⟩
  have hfun : c63_X0 c = fun k => c63_poch c k - c * (c63_poch c k * (1 / ((k : ℝ) + 1 + c))) := by
    funext k
    exact c63_X0_eq_sub hc k
  rw [hfun, c63_fwdDiff_iterate_sub, c63_fwdDiff_iterate_const_mul]
  have h1 : |c63_fwdDiff^[d] (c63_poch c) n| ≤ P d * c63_poch c n / ((n : ℝ) + 1) ^ d :=
    c64_fwdDiff_poch_abs_le hc d n
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hn1_ge : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have h2 : |c63_fwdDiff^[d] (fun k => c63_poch c k * (1 / ((k : ℝ) + 1 + c))) n| ≤
      C1 * c63_poch c n / ((n : ℝ) + 1) ^ d := by
    rw [c63_fwdDiff_leibniz]
    calc
      |∑ j ∈ Finset.range (d + 1),
          (Nat.choose d j : ℝ) * c63_fwdDiff^[j] (c63_poch c) n *
            c63_fwdDiff^[d - j] (fun k => 1 / ((k : ℝ) + 1 + c)) (n + j)|
          ≤ ∑ j ∈ Finset.range (d + 1),
              |(Nat.choose d j : ℝ) * c63_fwdDiff^[j] (c63_poch c) n *
                c63_fwdDiff^[d - j] (fun k => 1 / ((k : ℝ) + 1 + c)) (n + j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (d + 1),
              ((Nat.choose d j : ℝ) * P j * ((d - j).factorial : ℝ)) *
                (c63_poch c n / ((n : ℝ) + 1) ^ d) := by
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (Nat.choose d j))]
        have hA := c64_fwdDiff_poch_abs_le hc j n
        have hB := c63_fwdDiff_inv_shift_abs_le hc (d - j) (n + j)
        have hnj_ge : (n : ℝ) + 1 ≤ ((n + j : ℕ) : ℝ) + 1 := by
          push_cast
          have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          linarith
        have hpow_le : ((n : ℝ) + 1) ^ (d - j) ≤ (((n + j : ℕ) : ℝ) + 1) ^ (d - j + 1) := by
          calc
            ((n : ℝ) + 1) ^ (d - j) ≤ ((n : ℝ) + 1) ^ (d - j + 1) :=
              pow_le_pow_right₀ hn1_ge (Nat.le_succ _)
            _ ≤ (((n + j : ℕ) : ℝ) + 1) ^ (d - j + 1) :=
              pow_le_pow_left₀ hn1.le hnj_ge _
        have hB' : |c63_fwdDiff^[d - j] (fun k => 1 / ((k : ℝ) + 1 + c)) (n + j)| ≤
            ((d - j).factorial : ℝ) / ((n : ℝ) + 1) ^ (d - j) := by
          refine hB.trans ?_
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hn1 _) hpow_le
        have hmul : |c63_fwdDiff^[j] (c63_poch c) n| *
              |c63_fwdDiff^[d - j] (fun k => 1 / ((k : ℝ) + 1 + c)) (n + j)| ≤
            (P j * c63_poch c n / ((n : ℝ) + 1) ^ j) *
              (((d - j).factorial : ℝ) / ((n : ℝ) + 1) ^ (d - j)) :=
          mul_le_mul hA hB' (abs_nonneg _)
            (div_nonneg (mul_nonneg (hP_nonneg j) (c63_poch_pos hc n).le) (pow_nonneg hn1.le j))
        have hmul2 : (Nat.choose d j : ℝ) *
              (|c63_fwdDiff^[j] (c63_poch c) n| *
                |c63_fwdDiff^[d - j] (fun k => 1 / ((k : ℝ) + 1 + c)) (n + j)|) ≤
            (Nat.choose d j : ℝ) *
              ((P j * c63_poch c n / ((n : ℝ) + 1) ^ j) *
                (((d - j).factorial : ℝ) / ((n : ℝ) + 1) ^ (d - j))) :=
          mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg _)
        have hexp : ((n : ℝ) + 1) ^ j * ((n : ℝ) + 1) ^ (d - j) = ((n : ℝ) + 1) ^ d := by
          rw [← pow_add, Nat.add_sub_of_le hjd]
        have heq : (Nat.choose d j : ℝ) *
              ((P j * c63_poch c n / ((n : ℝ) + 1) ^ j) *
                (((d - j).factorial : ℝ) / ((n : ℝ) + 1) ^ (d - j))) =
            ((Nat.choose d j : ℝ) * P j * ((d - j).factorial : ℝ)) *
              (c63_poch c n / ((n : ℝ) + 1) ^ d) := by
          calc
            (Nat.choose d j : ℝ) *
                ((P j * c63_poch c n / ((n : ℝ) + 1) ^ j) *
                  (((d - j).factorial : ℝ) / ((n : ℝ) + 1) ^ (d - j)))
                = ((Nat.choose d j : ℝ) * P j * ((d - j).factorial : ℝ)) *
                    (c63_poch c n / (((n : ℝ) + 1) ^ j * ((n : ℝ) + 1) ^ (d - j))) := by
              ring
            _ = ((Nat.choose d j : ℝ) * P j * ((d - j).factorial : ℝ)) *
                  (c63_poch c n / ((n : ℝ) + 1) ^ d) := by
              rw [hexp]
        have hmul3 : (Nat.choose d j : ℝ) * |c63_fwdDiff^[j] (c63_poch c) n| *
              |c63_fwdDiff^[d - j] (fun k => 1 / ((k : ℝ) + 1 + c)) (n + j)| ≤
            ((Nat.choose d j : ℝ) * P j * ((d - j).factorial : ℝ)) *
              (c63_poch c n / ((n : ℝ) + 1) ^ d) := by
          linarith [hmul2, heq]
        exact hmul3
      _ = C1 * c63_poch c n / ((n : ℝ) + 1) ^ d := by
        rw [← Finset.sum_mul]
        ring
  calc
    |c63_fwdDiff^[d] (c63_poch c) n -
        c * c63_fwdDiff^[d] (fun k => c63_poch c k * (1 / ((k : ℝ) + 1 + c))) n|
        ≤ |c63_fwdDiff^[d] (c63_poch c) n| +
            |c * c63_fwdDiff^[d] (fun k => c63_poch c k * (1 / ((k : ℝ) + 1 + c))) n| :=
      abs_sub _ _
    _ = |c63_fwdDiff^[d] (c63_poch c) n| +
          c * |c63_fwdDiff^[d] (fun k => c63_poch c k * (1 / ((k : ℝ) + 1 + c))) n| := by
      rw [abs_mul, abs_of_nonneg hc]
    _ ≤ P d * c63_poch c n / ((n : ℝ) + 1) ^ d +
          c * (C1 * c63_poch c n / ((n : ℝ) + 1) ^ d) := by
      linarith [h1, mul_le_mul_of_nonneg_left h2 hc]
    _ = (P d + c * C1) * c63_poch c n / ((n : ℝ) + 1) ^ d := by ring

private lemma c64_prod_one_add_bounds {δ : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (N0 : ℕ)
    (hbound : ∀ k ≥ N0, |δ k| ≤ M / ((k : ℝ) + 1) ^ 2)
    (hhalf : ∀ k ≥ N0, |δ k| ≤ 1 / 2) (n : ℕ) :
    Real.exp (-(4 * M)) ≤ ∏ k ∈ Finset.Ico N0 n, (1 + δ k) ∧
      ∏ k ∈ Finset.Ico N0 n, (1 + δ k) ≤ Real.exp (2 * M) := by
  have hsum_le : ∑ k ∈ Finset.Ico N0 n, M / ((k : ℝ) + 1) ^ 2 ≤ 2 * M := by
    have hsub : Finset.Ico N0 n ⊆ Finset.range n := fun k hk =>
      Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    have h1 : ∑ k ∈ Finset.Ico N0 n, M / ((k : ℝ) + 1) ^ 2 ≤
        ∑ k ∈ Finset.range n, M / ((k : ℝ) + 1) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ =>
        div_nonneg hM (sq_nonneg _))
    have h2 : ∑ k ∈ Finset.range n, M / ((k : ℝ) + 1) ^ 2 =
        M * ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    have h3 : ∑ k ∈ Finset.range n, (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ 2 := c64_sum_inv_sq_le_two n
    nlinarith
  have hprod_le : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
      (∀ k ∈ s, 0 ≤ f k) → (∀ k ∈ s, f k ≤ g k) →
      ∏ k ∈ s, f k ≤ ∏ k ∈ s, g k := by
    intro s f g hf hfg
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons]
      have ha0 := hf a (Finset.mem_cons_self a s)
      have ha1 := hfg a (Finset.mem_cons_self a s)
      have hs0 : ∀ k ∈ s, 0 ≤ f k := fun k hk => hf k (Finset.mem_cons_of_mem hk)
      have hs1 : ∀ k ∈ s, f k ≤ g k := fun k hk => hfg k (Finset.mem_cons_of_mem hk)
      exact mul_le_mul ha1 (ih hs0 hs1) (Finset.prod_nonneg hs0) (ha0.trans ha1)
  constructor
  · have hstep : ∀ k ∈ Finset.Ico N0 n,
        Real.exp (-(2 * (M / ((k : ℝ) + 1) ^ 2))) ≤ 1 + δ k := by
      intro k hk
      have hkN : N0 ≤ k := (Finset.mem_Ico.mp hk).1
      have hdk := hhalf k hkN
      have hbm := hbound k hkN
      have h12 : (1 : ℝ) / 2 ≤ 1 + δ k := by linarith [neg_abs_le (δ k)]
      have hmul : (1 : ℝ) ≤ (1 + δ k) * (1 + 2 * |δ k|) := by
        nlinarith [neg_abs_le (δ k), abs_nonneg (δ k)]
      have hexp1 : 1 + 2 * |δ k| ≤ Real.exp (2 * (M / ((k : ℝ) + 1) ^ 2)) := by
        calc
          1 + 2 * |δ k| = 2 * |δ k| + 1 := by ring
          _ ≤ Real.exp (2 * |δ k|) := Real.add_one_le_exp _
          _ ≤ Real.exp (2 * (M / ((k : ℝ) + 1) ^ 2)) := Real.exp_le_exp.mpr (by linarith)
      have hmul2 : (1 : ℝ) ≤ (1 + δ k) * Real.exp (2 * (M / ((k : ℝ) + 1) ^ 2)) :=
        hmul.trans (mul_le_mul_of_nonneg_left hexp1 (by linarith))
      have hpos : 0 < Real.exp (-(2 * (M / ((k : ℝ) + 1) ^ 2))) := Real.exp_pos _
      calc
        Real.exp (-(2 * (M / ((k : ℝ) + 1) ^ 2)))
            = Real.exp (-(2 * (M / ((k : ℝ) + 1) ^ 2))) * 1 := by ring
        _ ≤ Real.exp (-(2 * (M / ((k : ℝ) + 1) ^ 2))) *
              ((1 + δ k) * Real.exp (2 * (M / ((k : ℝ) + 1) ^ 2))) :=
          mul_le_mul_of_nonneg_left hmul2 hpos.le
        _ = (1 + δ k) * (Real.exp (-(2 * (M / ((k : ℝ) + 1) ^ 2))) *
              Real.exp (2 * (M / ((k : ℝ) + 1) ^ 2))) := by ring
        _ = 1 + δ k := by rw [← Real.exp_add]; simp
    have hprod := hprod_le (Finset.Ico N0 n)
      (fun k => Real.exp (-(2 * (M / ((k : ℝ) + 1) ^ 2)))) (fun k => 1 + δ k)
      (fun k _ => (Real.exp_pos _).le) hstep
    rw [← Real.exp_sum] at hprod
    have hsum2 : -(4 * M) ≤ ∑ k ∈ Finset.Ico N0 n, -(2 * (M / ((k : ℝ) + 1) ^ 2)) := by
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      linarith
    exact (Real.exp_le_exp.mpr hsum2).trans hprod
  · have hstep : ∀ k ∈ Finset.Ico N0 n,
        1 + δ k ≤ Real.exp (M / ((k : ℝ) + 1) ^ 2) := by
      intro k hk
      have hkN : N0 ≤ k := (Finset.mem_Ico.mp hk).1
      calc
        1 + δ k = δ k + 1 := by ring
        _ ≤ Real.exp (δ k) := Real.add_one_le_exp _
        _ ≤ Real.exp (M / ((k : ℝ) + 1) ^ 2) :=
          Real.exp_le_exp.mpr ((le_abs_self _).trans (hbound k hkN))
    have hprod := hprod_le (Finset.Ico N0 n)
      (fun k => 1 + δ k) (fun k => Real.exp (M / ((k : ℝ) + 1) ^ 2))
      (fun k hk => by
        have := hhalf k (Finset.mem_Ico.mp hk).1
        linarith [neg_abs_le (δ k)])
      hstep
    rw [← Real.exp_sum] at hprod
    exact hprod.trans (Real.exp_le_exp.mpr hsum_le)

private lemma c65_fwdDiff_iterate_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (d : ℕ) :
    ∀ n : ℕ, c63_fwdDiff^[d] (fun k => ∑ i ∈ s, f i k) n = ∑ i ∈ s, c63_fwdDiff^[d] (f i) n := by
  induction d with
  | zero => intro n; rfl
  | succ d ih =>
    intro n
    simp only [Function.iterate_succ_apply']
    change c63_fwdDiff^[d] (fun k => ∑ i ∈ s, f i k) (n + 1) -
        c63_fwdDiff^[d] (fun k => ∑ i ∈ s, f i k) n =
      ∑ i ∈ s, (c63_fwdDiff^[d] (f i) (n + 1) - c63_fwdDiff^[d] (f i) n)
    rw [ih (n + 1), ih n, Finset.sum_sub_distrib]

private lemma c65_fwdDiff_pow_eq_zero (d : ℕ) :
    ∀ r n : ℕ, r < d → c63_fwdDiff^[d] (fun k : ℕ => (k : ℝ) ^ r) n = 0 := by
  induction d with
  | zero => intro r n hr; omega
  | succ d ih =>
    intro r n hr
    rw [Function.iterate_succ_apply]
    have hstep : c63_fwdDiff (fun k : ℕ => (k : ℝ) ^ r) =
        fun k : ℕ => ∑ j ∈ Finset.range r, (r.choose j : ℝ) * (k : ℝ) ^ j := by
      funext k
      change ((k + 1 : ℕ) : ℝ) ^ r - (k : ℝ) ^ r = _
      rw [Nat.cast_add, Nat.cast_one, add_pow, Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, one_pow, mul_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hstep, c65_fwdDiff_iterate_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [c63_fwdDiff_iterate_const_mul, ih j n (by rw [Finset.mem_range] at hj; omega), mul_zero]

private lemma c65_fwdDiff_poly_eq_zero (P : Polynomial ℝ) {d : ℕ} (hd : P.natDegree < d) (n : ℕ) :
    c63_fwdDiff^[d] (fun k : ℕ => P.eval (k : ℝ)) n = 0 := by
  have heq : (fun k : ℕ => P.eval (k : ℝ)) =
      fun k : ℕ => ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * (k : ℝ) ^ i := by
    funext k
    exact P.eval_eq_sum_range (k : ℝ)
  rw [heq, c65_fwdDiff_iterate_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [c63_fwdDiff_iterate_const_mul,
    c65_fwdDiff_pow_eq_zero d i n (by rw [Finset.mem_range] at hi; omega), mul_zero]

private lemma c65_poch_nat_eq (m n : ℕ) :
    c63_poch (m : ℝ) n =
      (∏ j ∈ Finset.range m, ((n : ℝ) + 1 + (j : ℝ))) / (m.factorial : ℝ) := by
  have hfac_ne : (m.factorial : ℝ) ≠ 0 := by positivity
  induction n with
  | zero =>
    have h0 : c63_poch (m : ℝ) 0 = 1 := by
      simp only [c63_poch, Finset.range_zero, Finset.prod_empty]
    rw [h0]
    simp only [Nat.cast_zero]
    have hprod : ∏ j ∈ Finset.range m, ((0 : ℝ) + 1 + (j : ℝ)) = (m.factorial : ℝ) := by
      clear hfac_ne h0
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
        push_cast
        ring
    rw [hprod, div_self hfac_ne]
  | succ n ih =>
    rw [c63_poch_succ, ih]
    have hn_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hshift : (∏ j ∈ Finset.range m, ((n : ℝ) + 1 + (j : ℝ))) * ((n : ℝ) + 1 + (m : ℝ)) =
        ((n : ℝ) + 1) * ∏ j ∈ Finset.range m, (((n + 1 : ℕ) : ℝ) + 1 + (j : ℝ)) := by
      rw [← Finset.prod_range_succ, Finset.prod_range_succ']
      simp only [Nat.cast_zero, add_zero]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ => ?_
      push_cast
      ring
    calc (∏ j ∈ Finset.range m, ((n : ℝ) + 1 + (j : ℝ))) / (m.factorial : ℝ) *
          (1 + (m : ℝ) / ((n : ℝ) + 1))
        = (∏ j ∈ Finset.range m, ((n : ℝ) + 1 + (j : ℝ))) * ((n : ℝ) + 1 + (m : ℝ)) /
          ((m.factorial : ℝ) * ((n : ℝ) + 1)) := by field_simp [hfac_ne, hn_ne]
      _ = ((n : ℝ) + 1) * (∏ j ∈ Finset.range m, (((n + 1 : ℕ) : ℝ) + 1 + (j : ℝ))) /
          ((m.factorial : ℝ) * ((n : ℝ) + 1)) := by rw [hshift]
      _ = (∏ j ∈ Finset.range m, (((n + 1 : ℕ) : ℝ) + 1 + (j : ℝ))) / (m.factorial : ℝ) := by
          field_simp [hfac_ne, hn_ne]

private lemma c66_harmonic_factor_bounds (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    {c C_e : ℝ} (hc : 0 ≤ c) (hCe : 0 ≤ C_e) {d_err N1 : ℕ} (hd : 2 ≤ d_err)
    (hN1 : ∀ n ≥ N1, |c57_eps b n - c / ((n : ℝ) + 1)| ≤ C_e / ((n : ℝ) + 1) ^ d_err) :
    ∃ (A : ℕ → ℝ) (N0 : ℕ) (A_lo A_hi C_A : ℝ),
      0 < A_lo ∧ 0 ≤ C_A ∧
      (∀ n, c21_X b n = A n * c63_X0 c n) ∧
      (∀ n ≥ N0, A_lo ≤ A n ∧ A n ≤ A_hi) ∧
      (∀ j ≥ 1, ∀ n ≥ N0, |c63_fwdDiff^[j] A n| ≤ (2 : ℝ) ^ (j - 1) * C_A / ((n : ℝ) + 1) ^ d_err) := by
  have h1eps_pos : ∀ n : ℕ, 0 < 1 + c57_eps b n := by
    have hprod : ∀ n : ℕ, 0 < ∏ k ∈ Finset.range n, (1 + c57_eps b k) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have hstep := c58_toy_X_mul_one_add_eps_eq_prod b hpos k
        have hX := c21_X_pos b hpos k
        have h1 : 0 < 1 + c57_eps b k := by nlinarith
        rw [Finset.prod_range_succ]
        exact mul_pos ih h1
    intro n
    have hstep := c58_toy_X_mul_one_add_eps_eq_prod b hpos n
    have hX := c21_X_pos b hpos n
    have hp := hprod n
    nlinarith
  let δ : ℕ → ℝ := fun k => (c57_eps b k - c / ((k : ℝ) + 1)) / (1 + c / ((k : ℝ) + 1))
  let R : ℕ → ℝ := fun n => (∏ k ∈ Finset.range n, (1 + c57_eps b k)) / c63_poch c n
  let A : ℕ → ℝ := fun n => c21_X b n / c63_X0 c n
  have hden_ge_one : ∀ k : ℕ, (1 : ℝ) ≤ 1 + c / ((k : ℝ) + 1) := fun k => by
    have hpos_k : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have : 0 ≤ c / ((k : ℝ) + 1) := div_nonneg hc hpos_k.le
    linarith
  have h1eps_eq : ∀ k : ℕ, 1 + c57_eps b k = (1 + c / ((k : ℝ) + 1)) * (1 + δ k) := fun k => by
    have hd_pos : 0 < 1 + c / ((k : ℝ) + 1) := lt_of_lt_of_le zero_lt_one (hden_ge_one k)
    dsimp [δ]
    field_simp [hd_pos.ne']
    ring
  have hR_step : ∀ n : ℕ, R (n + 1) = R n * (1 + δ n) := fun n => by
    have hp_pos : 0 < c63_poch c n := c63_poch_pos hc n
    have hd_pos : 0 < 1 + c / ((n : ℝ) + 1) := lt_of_lt_of_le zero_lt_one (hden_ge_one n)
    dsimp [R]
    rw [Finset.prod_range_succ, c63_poch_succ, h1eps_eq n]
    field_simp [hp_pos.ne', hd_pos.ne']
  have hX0_mul : ∀ n : ℕ, c63_X0 c n * (1 + c / ((n : ℝ) + 1)) = c63_poch c n := fun n => by
    rw [c63_X0_eq_sub hc n]
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 1 + c := by linarith
    field_simp [h1.ne', h2.ne']
    ring
  have hA_eq : ∀ n : ℕ, A n = R n / (1 + δ n) := fun n => by
    have hd_pos : 0 < 1 + c / ((n : ℝ) + 1) := lt_of_lt_of_le zero_lt_one (hden_ge_one n)
    have h1d_pos : 0 < 1 + δ n := by
      have h1 := h1eps_pos n
      rw [h1eps_eq n] at h1
      nlinarith
    have hX0_pos : 0 < c63_X0 c n := c63_X0_pos hc n
    have hp_pos : 0 < c63_poch c n := c63_poch_pos hc n
    have hprod := c58_toy_X_mul_one_add_eps_eq_prod b hpos n
    rw [h1eps_eq n] at hprod
    dsimp [A, R]
    rw [div_eq_div_iff hX0_pos.ne' h1d_pos.ne']
    have hkey2 : (c21_X b n * (1 + δ n)) * c63_poch c n =
        (∏ k ∈ Finset.range n, (1 + c57_eps b k)) * c63_X0 c n := by
      calc (c21_X b n * (1 + δ n)) * c63_poch c n
          = (c21_X b n * (1 + δ n)) * (c63_X0 c n * (1 + c / ((n : ℝ) + 1))) := by rw [hX0_mul n]
        _ = ((1 + c / ((n : ℝ) + 1)) * (1 + δ n) * c21_X b n) * c63_X0 c n := by ring
        _ = (∏ k ∈ Finset.range n, (1 + c57_eps b k)) * c63_X0 c n := by rw [hprod]
    field_simp [hp_pos.ne']
    linarith
  let N0 : ℕ := max N1 ⌈2 * C_e⌉₊
  have hδ_pow : ∀ k ≥ N0, |δ k| ≤ C_e / ((k : ℝ) + 1) ^ d_err := fun k hk => by
    have hk1 : N1 ≤ k := le_trans (le_max_left _ _) hk
    have hd_ge : (1 : ℝ) ≤ 1 + c / ((k : ℝ) + 1) := hden_ge_one k
    have hd_pos : 0 < 1 + c / ((k : ℝ) + 1) := lt_of_lt_of_le zero_lt_one hd_ge
    dsimp [δ]
    rw [abs_div, abs_of_pos hd_pos]
    exact le_trans (div_le_self (abs_nonneg _) hd_ge) (hN1 k hk1)
  have hδ_sq : ∀ k ≥ N0, |δ k| ≤ C_e / ((k : ℝ) + 1) ^ 2 := fun k hk => by
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpow : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ d_err := pow_le_pow_right₀ h1 hd
    exact le_trans (hδ_pow k hk) (div_le_div_of_nonneg_left hCe (by positivity) hpow)
  have hδ_half : ∀ k ≥ N0, |δ k| ≤ 1 / 2 := fun k hk => by
    have hk_ceil : ⌈2 * C_e⌉₊ ≤ k := le_trans (le_max_right _ _) hk
    have h2Ce : 2 * C_e ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hk_ceil)
    have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hsq : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
    have hle1 : C_e / ((k : ℝ) + 1) ^ 2 ≤ C_e / ((k : ℝ) + 1) :=
      div_le_div_of_nonneg_left hCe (by positivity) hsq
    have hle2 : C_e / ((k : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact le_trans (hδ_sq k hk) (le_trans hle1 hle2)
  have hR_prod : ∀ n ≥ N0, R n = R N0 * ∏ k ∈ Finset.Ico N0 n, (1 + δ k) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [hR_step k, ih, Finset.prod_Ico_succ_top hk]
      ring
  have hRN0_pos : 0 < R N0 := by
    dsimp [R]
    exact div_pos (Finset.prod_pos (fun k _ => h1eps_pos k)) (c63_poch_pos hc N0)
  let R_lo : ℝ := R N0 * Real.exp (-(4 * C_e))
  let R_hi : ℝ := R N0 * Real.exp (2 * C_e)
  have hR_lo_pos : 0 < R_lo := mul_pos hRN0_pos (Real.exp_pos _)
  have hR_hi_pos : 0 < R_hi := mul_pos hRN0_pos (Real.exp_pos _)
  have hR_bounds : ∀ n ≥ N0, R_lo ≤ R n ∧ R n ≤ R_hi := fun n hn => by
    have hb := c64_prod_one_add_bounds hCe N0 hδ_sq hδ_half n
    rw [hR_prod n hn]
    exact ⟨mul_le_mul_of_nonneg_left hb.1 hRN0_pos.le, mul_le_mul_of_nonneg_left hb.2 hRN0_pos.le⟩
  let A_lo : ℝ := (2 / 3) * R_lo
  let A_hi : ℝ := 2 * R_hi
  let C_A : ℝ := 14 * R_hi * C_e
  have hdiff1 : ∀ n ≥ N0, |c63_fwdDiff A n| ≤ C_A / ((n : ℝ) + 1) ^ d_err := fun n hn => by
    have hn1 : N0 ≤ n + 1 := Nat.le_succ_of_le hn
    have hdn := hδ_half n hn
    have hdn1 := hδ_half (n + 1) hn1
    have h1dn_lo : (1 : ℝ) / 2 ≤ 1 + δ n := by linarith [(abs_le.mp hdn).1]
    have h1dn1_lo : (1 : ℝ) / 2 ≤ 1 + δ (n + 1) := by linarith [(abs_le.mp hdn1).1]
    have hden_lo : (1 : ℝ) / 4 ≤ (1 + δ n) * (1 + δ (n + 1)) := by nlinarith
    have hden_pos : 0 < (1 + δ n) * (1 + δ (n + 1)) := by linarith
    have hR_pos : 0 ≤ R n := le_trans hR_lo_pos.le (hR_bounds n hn).1
    have hR_le : R n ≤ R_hi := (hR_bounds n hn).2
    have hdiff_eq : c63_fwdDiff A n =
        R n * (2 * δ n + (δ n) ^ 2 - δ (n + 1)) / ((1 + δ n) * (1 + δ (n + 1))) := by
      change A (n + 1) - A n = _
      rw [hA_eq (n + 1), hA_eq n, hR_step n]
      field_simp [(show 0 < 1 + δ n by linarith).ne', (show 0 < 1 + δ (n + 1) by linarith).ne']
      ring
    have hnum_le : |2 * δ n + (δ n) ^ 2 - δ (n + 1)| ≤ (7 / 2) * (C_e / ((n : ℝ) + 1) ^ d_err) := by
      have htri1 : |2 * δ n + (δ n) ^ 2 - δ (n + 1)| ≤ |2 * δ n + (δ n) ^ 2| + |δ (n + 1)| :=
        abs_sub _ _
      have htri2 : |2 * δ n + (δ n) ^ 2| ≤ |2 * δ n| + |(δ n) ^ 2| := abs_add_le _ _
      have h2d : |2 * δ n| = 2 * |δ n| := by rw [abs_mul, abs_of_pos (by norm_num)]
      have hsq : |(δ n) ^ 2| ≤ (1 / 2) * |δ n| := by
        rw [abs_pow, sq]
        nlinarith [abs_nonneg (δ n)]
      have hdn_p := hδ_pow n hn
      have hdn1_p : |δ (n + 1)| ≤ C_e / ((n : ℝ) + 1) ^ d_err := by
        have h1 := hδ_pow (n + 1) hn1
        have hinc : ((n : ℝ) + 1) ^ d_err ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ d_err := by
          gcongr

          linarith
        exact le_trans h1 (div_le_div_of_nonneg_left hCe (by positivity) hinc)
      linarith
    rw [hdiff_eq, abs_div, abs_mul, abs_of_nonneg hR_pos, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have hCe_div : 0 ≤ C_e / ((n : ℝ) + 1) ^ d_err := by positivity
    have hprod_le : R n * |2 * δ n + (δ n) ^ 2 - δ (n + 1)| ≤
        R_hi * ((7 / 2) * (C_e / ((n : ℝ) + 1) ^ d_err)) :=
      mul_le_mul hR_le hnum_le (abs_nonneg _) hR_hi_pos.le
    have hrew : (C_A / ((n : ℝ) + 1) ^ d_err) * (1 / 4) =
        R_hi * ((7 / 2) * (C_e / ((n : ℝ) + 1) ^ d_err)) := by
      dsimp [C_A]
      ring
    have hCA_nonneg : 0 ≤ C_A / ((n : ℝ) + 1) ^ d_err := by positivity
    nlinarith
  refine ⟨A, N0, A_lo, A_hi, C_A, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro n
    dsimp [A]
    exact (div_mul_cancel₀ (c21_X b n) (c63_X0_pos hc n).ne').symm
  · intro n hn
    have hdn := hδ_half n hn
    have h1dn_lo : (1 : ℝ) / 2 ≤ 1 + δ n := by linarith [(abs_le.mp hdn).1]
    have h1dn_hi : 1 + δ n ≤ 3 / 2 := by linarith [(abs_le.mp hdn).2]
    have h1dn_pos : 0 < 1 + δ n := by linarith
    have hRb := hR_bounds n hn
    rw [hA_eq n]
    constructor
    · dsimp [A_lo]
      rw [le_div_iff₀ h1dn_pos]
      nlinarith
    · dsimp [A_hi]
      rw [div_le_iff₀ h1dn_pos]
      nlinarith
  · intro j hj n hn
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [Function.iterate_succ_apply]
    have hM : ∀ k ≤ j', |c63_fwdDiff A (n + k)| ≤ C_A / ((n : ℝ) + 1) ^ d_err := fun k _ => by
      have h1 := hdiff1 (n + k) (by omega)
      have hinc : ((n : ℝ) + 1) ^ d_err ≤ (((n + k : ℕ) : ℝ) + 1) ^ d_err := by
        gcongr

        linarith
      exact le_trans h1 (div_le_div_of_nonneg_left (by positivity) (by positivity) hinc)
    have hbd := c63_fwdDiff_abs_le_two_pow (c63_fwdDiff A) j' n hM
    simpa [Nat.add_sub_cancel, mul_div_assoc] using hbd

private lemma c67_toy_fwdDiff_X0_integer_exact (m n : ℕ) :
    c63_fwdDiff^[m + 1] (c63_X0 (m : ℝ)) n =
      ((m : ℝ) * ((m + 1).factorial : ℝ)) /
        ∏ i ∈ Finset.range (m + 2), ((n : ℝ) + 1 + (m : ℝ) + (i : ℝ)) := by
  let F : Polynomial ℝ :=
    (Polynomial.X + 1) * ∏ j ∈ Finset.range m, (Polynomial.X + 1 + Polynomial.C (j : ℝ))
  let r : ℝ := -((m : ℝ) + 1)
  let G : Polynomial ℝ := F - Polynomial.C (F.eval r)
  have hprod_eval :
      ∏ j ∈ Finset.range m, (r + 1 + (j : ℝ)) = (-1 : ℝ) ^ m * (m.factorial : ℝ) := by
    have h1 : ∀ j ∈ Finset.range m, r + 1 + (j : ℝ) = (-1 : ℝ) * ((m - j : ℕ) : ℝ) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hjle : j ≤ m := le_of_lt hj
      rw [Nat.cast_sub hjle]
      dsimp only [r]
      ring
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    congr 1
    have hrefl := Finset.prod_range_reflect (fun j => ((j + 1 : ℕ) : ℝ)) m
    have h2 : ∀ j ∈ Finset.range m, ((m - j : ℕ) : ℝ) = (((m - 1 - j) + 1 : ℕ) : ℝ) := by
      intro j hj
      rw [Finset.mem_range] at hj
      congr 1
      omega
    rw [Finset.prod_congr rfl h2, hrefl]
    clear h1 h2 hrefl
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
      push_cast
      ring
  have hFeval : F.eval r = (-1 : ℝ) ^ (m + 1) * (m : ℝ) * (m.factorial : ℝ) := by
    simp only [F, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_C]
    rw [hprod_eval]
    dsimp only [r]
    ring
  have hGroot : G.IsRoot r := by
    simp [G, Polynomial.IsRoot]
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hGroot
  have hQdeg : Q.natDegree < m + 1 := by
    have hX1 : (Polynomial.X + (1 : Polynomial ℝ)).natDegree ≤ 1 := by
      calc (Polynomial.X + (1 : Polynomial ℝ)).natDegree
          ≤ max Polynomial.X.natDegree (1 : Polynomial ℝ).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ 1 := by simp
    have hprod_deg :
        (∏ j ∈ Finset.range m, (Polynomial.X + 1 + Polynomial.C (j : ℝ))).natDegree ≤ m := by
      calc (∏ j ∈ Finset.range m, (Polynomial.X + 1 + Polynomial.C (j : ℝ))).natDegree
          ≤ ∑ j ∈ Finset.range m, (Polynomial.X + 1 + Polynomial.C (j : ℝ)).natDegree :=
            Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ _j ∈ Finset.range m, 1 := by
            refine Finset.sum_le_sum fun j _ => ?_
            calc (Polynomial.X + 1 + Polynomial.C (j : ℝ)).natDegree
                ≤ max (Polynomial.X + (1 : Polynomial ℝ)).natDegree
                    (Polynomial.C (j : ℝ)).natDegree := Polynomial.natDegree_add_le _ _
              _ ≤ 1 := by simp
        _ = m := by simp
    have hFdeg : F.natDegree ≤ m + 1 := by
      calc F.natDegree
          ≤ (Polynomial.X + (1 : Polynomial ℝ)).natDegree +
              (∏ j ∈ Finset.range m, (Polynomial.X + 1 + Polynomial.C (j : ℝ))).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 1 + m := add_le_add hX1 hprod_deg
        _ = m + 1 := by omega
    have hGdeg : G.natDegree ≤ m + 1 := by
      calc G.natDegree
          ≤ max F.natDegree (Polynomial.C (F.eval r)).natDegree := Polynomial.natDegree_sub_le _ _
        _ ≤ m + 1 := by simp [hFdeg]
    by_cases hQ0 : Q = 0
    · simp [hQ0]
    · have hXr : Polynomial.X - Polynomial.C r ≠ 0 := Polynomial.X_sub_C_ne_zero r
      have hdeg_eq : G.natDegree = (Polynomial.X - Polynomial.C r).natDegree + Q.natDegree := by
        rw [hQ, Polynomial.natDegree_mul hXr hQ0]
      rw [Polynomial.natDegree_X_sub_C] at hdeg_eq
      omega
  have hX0_eq : ∀ k : ℕ, c63_X0 (m : ℝ) k =
      (Polynomial.C ((m.factorial : ℝ)⁻¹) * Q).eval (k : ℝ) +
        ((-1 : ℝ) ^ (m + 1) * (m : ℝ)) * (1 / ((k : ℝ) + 1 + (m : ℝ))) := by
    intro k
    have hGk := congr_arg (Polynomial.eval (k : ℝ)) hQ
    simp only [G, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X] at hGk
    rw [hFeval] at hGk
    simp only [F, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_prod, Polynomial.eval_C] at hGk
    have hsub : (k : ℝ) - r = (k : ℝ) + 1 + (m : ℝ) := by dsimp only [r]; ring
    rw [hsub] at hGk
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := by positivity
    have hden_ne : (k : ℝ) + 1 + (m : ℝ) ≠ 0 := by positivity
    have hX0_sub := c63_X0_eq_sub (Nat.cast_nonneg m) k
    rw [c65_poch_nat_eq] at hX0_sub
    rw [hX0_sub]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    field_simp [hfac_ne, hden_ne]
    nlinarith [hGk]
  have hfun : c63_X0 (m : ℝ) =
      (fun k : ℕ => (Polynomial.C ((m.factorial : ℝ)⁻¹) * Q).eval (k : ℝ) +
        ((-1 : ℝ) ^ (m + 1) * (m : ℝ)) * (1 / ((k : ℝ) + 1 + (m : ℝ)))) := funext hX0_eq
  rw [hfun]
  have hadd : ∀ d (f g : ℕ → ℝ) (k : ℕ),
      c63_fwdDiff^[d] (fun i => f i + g i) k = c63_fwdDiff^[d] f k + c63_fwdDiff^[d] g k := by
    intro d
    induction d with
    | zero => intro f g k; rfl
    | succ d ih =>
      intro f g k
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
      simp only [c63_fwdDiff]
      rw [ih f g (k + 1), ih f g k]
      ring
  rw [hadd, c63_fwdDiff_iterate_const_mul]
  have hPQdeg : (Polynomial.C ((m.factorial : ℝ)⁻¹) * Q).natDegree < m + 1 := by
    calc (Polynomial.C ((m.factorial : ℝ)⁻¹) * Q).natDegree
        ≤ (Polynomial.C ((m.factorial : ℝ)⁻¹)).natDegree + Q.natDegree := Polynomial.natDegree_mul_le
      _ < m + 1 := by simp [hQdeg]
  rw [c65_fwdDiff_poly_eq_zero _ hPQdeg n, zero_add]
  rw [c63_fwdDiff_inv_shift (Nat.cast_nonneg m) (m + 1) n]
  have hprod_comm :
      ∏ i ∈ Finset.range (m + 2), ((n : ℝ) + 1 + (i : ℝ) + (m : ℝ)) =
        ∏ i ∈ Finset.range (m + 2), ((n : ℝ) + 1 + (m : ℝ) + (i : ℝ)) := by
    refine Finset.prod_congr rfl fun i _ => by ring
  rw [hprod_comm]
  have hneg : ((-1 : ℝ) ^ (m + 1)) * ((-1 : ℝ) ^ (m + 1)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc ((-1 : ℝ) ^ (m + 1) * (m : ℝ)) *
        (((-1 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ)) /
          ∏ i ∈ Finset.range (m + 2), ((n : ℝ) + 1 + (m : ℝ) + (i : ℝ)))
      = (((-1 : ℝ) ^ (m + 1) * (-1 : ℝ) ^ (m + 1)) * ((m : ℝ) * ((m + 1).factorial : ℝ))) /
          ∏ i ∈ Finset.range (m + 2), ((n : ℝ) + 1 + (m : ℝ) + (i : ℝ)) := by ring
    _ = ((m : ℝ) * ((m + 1).factorial : ℝ)) /
          ∏ i ∈ Finset.range (m + 2), ((n : ℝ) + 1 + (m : ℝ) + (i : ℝ)) := by rw [hneg, one_mul]

private lemma c67_fwdDiff_mul_X0_leibniz_tail {A : ℕ → ℝ} {c C_A : ℝ} {d d_err N0 : ℕ}
    (hc : 0 ≤ c) (hCA : 0 ≤ C_A)
    (hA_diff : ∀ j ≥ 1, ∀ n ≥ N0,
      |c63_fwdDiff^[j] A n| ≤ (2 : ℝ) ^ (j - 1) * C_A / ((n : ℝ) + 1) ^ d_err) :
    ∃ C_tail : ℝ, 0 ≤ C_tail ∧ ∀ n ≥ N0,
      |c63_fwdDiff^[d] (fun k => A k * c63_X0 c k) n - A n * c63_fwdDiff^[d] (c63_X0 c) n| ≤
        C_tail * c63_poch c n / ((n : ℝ) + 1) ^ d_err := by
  have hCX : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ,
      |c63_fwdDiff^[k] (c63_X0 c) m| ≤ C * c63_poch c m / ((m : ℝ) + 1) ^ k :=
    fun k => c64_fwdDiff_X0_abs_le hc k
  choose CX hCX_nn hCX_bd using hCX
  refine ⟨∑ j ∈ Finset.range d,
      (Nat.choose d (j + 1) : ℝ) * ((2 : ℝ) ^ j * C_A) * (CX (d - (j + 1)) * (1 + c) ^ (j + 1)),
      ?_, ?_⟩
  · refine Finset.sum_nonneg fun j _ => ?_
    have h1 := hCX_nn (d - (j + 1))
    positivity
  · intro n hn
    rw [c63_fwdDiff_leibniz A (c63_X0 c) d n, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero, id_eq,
      Nat.sub_zero, add_zero, add_sub_cancel_right]
    calc |∑ j ∈ Finset.range d,
            (Nat.choose d (j + 1) : ℝ) * c63_fwdDiff^[j + 1] A n *
              c63_fwdDiff^[d - (j + 1)] (c63_X0 c) (n + (j + 1))|
        ≤ ∑ j ∈ Finset.range d,
            |(Nat.choose d (j + 1) : ℝ) * c63_fwdDiff^[j + 1] A n *
              c63_fwdDiff^[d - (j + 1)] (c63_X0 c) (n + (j + 1))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range d,
            ((Nat.choose d (j + 1) : ℝ) * ((2 : ℝ) ^ j * C_A) *
              (CX (d - (j + 1)) * (1 + c) ^ (j + 1))) *
              c63_poch c n / ((n : ℝ) + 1) ^ d_err := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have hA := hA_diff (j + 1) (by omega) n hn
          simp only [Nat.add_sub_cancel] at hA
          have hX0 := hCX_bd (d - (j + 1)) (n + (j + 1))
          have h1le : (1 : ℝ) ≤ ((↑(n + (j + 1)) : ℝ) + 1) ^ (d - (j + 1)) :=
            one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (n + (j + 1))])
          have hpadd : 0 ≤ c63_poch c (n + (j + 1)) := by
            have hXp := c63_X0_pos hc (n + (j + 1))
            have hXs := c63_X0_eq_sub hc (n + (j + 1))
            have hd0 : 0 < (↑(n + (j + 1)) : ℝ) + 1 + c := by positivity
            have hf : c63_X0 c (n + (j + 1)) =
                c63_poch c (n + (j + 1)) *
                  (((↑(n + (j + 1)) : ℝ) + 1) / ((↑(n + (j + 1)) : ℝ) + 1 + c)) := by
              rw [hXs]; field_simp [ne_of_gt hd0]; ring
            have hr : 0 < ((↑(n + (j + 1)) : ℝ) + 1) / ((↑(n + (j + 1)) : ℝ) + 1 + c) := by
              positivity
            nlinarith
          have hX0' : |c63_fwdDiff^[d - (j + 1)] (c63_X0 c) (n + (j + 1))| ≤
              CX (d - (j + 1)) * ((1 + c) ^ (j + 1) * c63_poch c n) := by
            calc |c63_fwdDiff^[d - (j + 1)] (c63_X0 c) (n + (j + 1))|
                ≤ CX (d - (j + 1)) * c63_poch c (n + (j + 1)) /
                    ((↑(n + (j + 1)) : ℝ) + 1) ^ (d - (j + 1)) := hX0
              _ ≤ CX (d - (j + 1)) * c63_poch c (n + (j + 1)) :=
                  div_le_self (mul_nonneg (hCX_nn _) hpadd) h1le
              _ ≤ CX (d - (j + 1)) * ((1 + c) ^ (j + 1) * c63_poch c n) :=
                  mul_le_mul_of_nonneg_left (c64_poch_add_le hc n (j + 1)) (hCX_nn _)
          have hmul :
              |c63_fwdDiff^[j + 1] A n| * |c63_fwdDiff^[d - (j + 1)] (c63_X0 c) (n + (j + 1))| ≤
                ((2 : ℝ) ^ j * C_A / ((n : ℝ) + 1) ^ d_err) *
                  (CX (d - (j + 1)) * ((1 + c) ^ (j + 1) * c63_poch c n)) :=
            mul_le_mul hA hX0' (abs_nonneg _) (by positivity)
          have hmul2 := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (Nat.choose d (j + 1)))
          calc (Nat.choose d (j + 1) : ℝ) * |c63_fwdDiff^[j + 1] A n| *
                  |c63_fwdDiff^[d - (j + 1)] (c63_X0 c) (n + (j + 1))|
              = (Nat.choose d (j + 1) : ℝ) *
                  (|c63_fwdDiff^[j + 1] A n| *
                    |c63_fwdDiff^[d - (j + 1)] (c63_X0 c) (n + (j + 1))|) := by ring
            _ ≤ (Nat.choose d (j + 1) : ℝ) *
                  (((2 : ℝ) ^ j * C_A / ((n : ℝ) + 1) ^ d_err) *
                    (CX (d - (j + 1)) * ((1 + c) ^ (j + 1) * c63_poch c n))) := hmul2
            _ = ((Nat.choose d (j + 1) : ℝ) * ((2 : ℝ) ^ j * C_A) *
                  (CX (d - (j + 1)) * (1 + c) ^ (j + 1))) *
                  c63_poch c n / ((n : ℝ) + 1) ^ d_err := by ring
      _ = (∑ j ∈ Finset.range d,
            (Nat.choose d (j + 1) : ℝ) * ((2 : ℝ) ^ j * C_A) *
              (CX (d - (j + 1)) * (1 + c) ^ (j + 1))) *
            c63_poch c n / ((n : ℝ) + 1) ^ d_err := by
          rw [Finset.sum_mul, Finset.sum_div]

private lemma c67_irrational_of_noninteger_harmonic_perturbation
    (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    {c C_e : ℝ} (hc : 0 < c) (hnotint : ∀ m : ℕ, c ≠ (m : ℝ)) (hCe : 0 ≤ C_e)
    {d_err N1 : ℕ} (hd2 : 2 ≤ d_err) (hdd : Nat.floor c + 1 ≤ d_err)
    (herr : ∀ n ≥ N1, |c57_eps b n - c / ((n : ℝ) + 1)| ≤ C_e / ((n : ℝ) + 1) ^ d_err) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  set d : ℕ := Nat.floor c + 1
  have hd : 1 ≤ d := by dsimp only [d]; omega
  have hc_nn : 0 ≤ c := le_of_lt hc
  have hm_lt_c : ((d - 1 : ℕ) : ℝ) < c := by
    have hdm : d - 1 = Nat.floor c := by dsimp only [d]; omega
    rw [hdm]
    exact lt_of_le_of_ne (Nat.floor_le hc_nn) (Ne.symm (hnotint (Nat.floor c)))
  have hc_lt_d : c < (d : ℝ) := by
    dsimp only [d]
    push_cast
    exact Nat.lt_floor_add_one c
  obtain ⟨A, N0, A_lo, A_hi, C_A, hAlo, hCA, hXeq, hAbd, hAdiff⟩ :=
    c66_harmonic_factor_bounds b hpos hc_nn hCe hd2 herr
  obtain ⟨C_tail, hCtail, htail⟩ :=
    c67_fwdDiff_mul_X0_leibniz_tail (d := d) hc_nn hCA hAdiff
  obtain ⟨C_X0, hCX0, hX0bd⟩ := c64_fwdDiff_X0_abs_le hc_nn d
  have hAhi_nn : 0 ≤ A_hi := le_trans (le_of_lt hAlo) ((hAbd N0 le_rfl).1.trans (hAbd N0 le_rfl).2)
  have hXfun : c21_X b = fun k => A k * c63_X0 c k := funext hXeq
  have hdiff : Filter.Tendsto (fun n => c63_fwdDiff^[d] (c21_X b) n) Filter.atTop (nhds 0) := by
    obtain ⟨q0, hq0⟩ := exists_nat_gt (1 / ((d : ℝ) - c))
    set q : ℕ := q0 + 1
    have hq_pos : 0 < q := by dsimp only [q]; omega
    have hq_gt : 1 < (q : ℝ) * ((d : ℝ) - c) := by
      have hdc : 0 < (d : ℝ) - c := sub_pos.mpr hc_lt_d
      have hq0_lt : (q0 : ℝ) < (q : ℝ) := by dsimp only [q]; push_cast; linarith
      have h1 : 1 / ((d : ℝ) - c) < (q : ℝ) := lt_trans hq0 hq0_lt
      rwa [div_lt_iff₀ hdc] at h1
    set p : ℕ := d * q - 1
    have hdq_ge : 1 ≤ d * q := Nat.mul_pos hd hq_pos
    have hqp : (q : ℝ) * c < (p : ℝ) := by
      have hp_cast : (p : ℝ) = (q : ℝ) * (d : ℝ) - 1 := by
        dsimp only [p]
        rw [Nat.cast_sub hdq_ge, Nat.cast_mul, Nat.cast_one, mul_comm]
      rw [mul_sub] at hq_gt
      linarith
    obtain ⟨Cp, hCp_pos, hCp⟩ := c64_poch_pow_le_poly hc_nn hqp
    set C_u : ℝ := C_tail + A_hi * C_X0
    have hCu_nn : 0 ≤ C_u := by positivity
    have hbd_pow : ∀ n ≥ N0,
        |c63_fwdDiff^[d] (c21_X b) n| ^ q ≤ (C_u ^ q * Cp) / ((n : ℝ) + 1) := by
      intro n hn
      have hpoch_nn : 0 ≤ c63_poch c n := le_of_lt (c63_poch_pos hc_nn n)
      have h1le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpow_le : ((n : ℝ) + 1) ^ d ≤ ((n : ℝ) + 1) ^ d_err :=
        pow_le_pow_right₀ h1le hdd
      have hAn_abs : |A n| ≤ A_hi := by
        rw [abs_of_nonneg (le_trans (le_of_lt hAlo) (hAbd n hn).1)]
        exact (hAbd n hn).2
      have hstep : |c63_fwdDiff^[d] (c21_X b) n| ≤ C_u * c63_poch c n / ((n : ℝ) + 1) ^ d := by
        rw [hXfun]
        have htri : |c63_fwdDiff^[d] (fun k => A k * c63_X0 c k) n| ≤
            |c63_fwdDiff^[d] (fun k => A k * c63_X0 c k) n - A n * c63_fwdDiff^[d] (c63_X0 c) n| +
              |A n * c63_fwdDiff^[d] (c63_X0 c) n| := by
          have := abs_add_le
            (c63_fwdDiff^[d] (fun k => A k * c63_X0 c k) n - A n * c63_fwdDiff^[d] (c63_X0 c) n)
            (A n * c63_fwdDiff^[d] (c63_X0 c) n)
          simpa using this
        have ht1 : C_tail * c63_poch c n / ((n : ℝ) + 1) ^ d_err ≤
            C_tail * c63_poch c n / ((n : ℝ) + 1) ^ d :=
          div_le_div_of_nonneg_left (mul_nonneg hCtail hpoch_nn) (by positivity) hpow_le
        have ht2 : |A n * c63_fwdDiff^[d] (c63_X0 c) n| ≤
            A_hi * (C_X0 * c63_poch c n / ((n : ℝ) + 1) ^ d) := by
          rw [abs_mul]
          exact mul_le_mul hAn_abs (hX0bd n) (abs_nonneg _) hAhi_nn
        calc |c63_fwdDiff^[d] (fun k => A k * c63_X0 c k) n|
            ≤ C_tail * c63_poch c n / ((n : ℝ) + 1) ^ d_err +
                |A n * c63_fwdDiff^[d] (c63_X0 c) n| := htri.trans (add_le_add (htail n hn) le_rfl)
          _ ≤ C_tail * c63_poch c n / ((n : ℝ) + 1) ^ d +
                A_hi * (C_X0 * c63_poch c n / ((n : ℝ) + 1) ^ d) := add_le_add ht1 ht2
          _ = C_u * c63_poch c n / ((n : ℝ) + 1) ^ d := by dsimp only [C_u]; ring
      have hpow_step : |c63_fwdDiff^[d] (c21_X b) n| ^ q ≤
          (C_u * c63_poch c n / ((n : ℝ) + 1) ^ d) ^ q :=
        pow_le_pow_left₀ (abs_nonneg _) hstep q
      have hden_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ (d * q) := by positivity
      have hmul_pow : (C_u * c63_poch c n / ((n : ℝ) + 1) ^ d) ^ q =
          C_u ^ q * (c63_poch c n) ^ q / ((n : ℝ) + 1) ^ (d * q) := by
        rw [div_pow, mul_pow, ← pow_mul]
      have hpoch_q : C_u ^ q * (c63_poch c n) ^ q / ((n : ℝ) + 1) ^ (d * q) ≤
          C_u ^ q * (Cp * ((n : ℝ) + 1) ^ p) / ((n : ℝ) + 1) ^ (d * q) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hCp n) (pow_nonneg hCu_nn q))
          (le_of_lt hden_pos)
      have hpow_split : ((n : ℝ) + 1) ^ (d * q) = ((n : ℝ) + 1) ^ p * ((n : ℝ) + 1) := by
        have hexp : d * q = p + 1 := by dsimp only [p]; omega
        rw [hexp, pow_succ]
      have hp_ne : ((n : ℝ) + 1) ^ p ≠ 0 := by positivity
      have hsimp : C_u ^ q * (Cp * ((n : ℝ) + 1) ^ p) / ((n : ℝ) + 1) ^ (d * q) =
          (C_u ^ q * Cp) / ((n : ℝ) + 1) := by
        calc C_u ^ q * (Cp * ((n : ℝ) + 1) ^ p) / ((n : ℝ) + 1) ^ (d * q)
            = ((C_u ^ q * Cp) * ((n : ℝ) + 1) ^ p) / (((n : ℝ) + 1) * ((n : ℝ) + 1) ^ p) := by
              rw [hpow_split]; ring
          _ = (C_u ^ q * Cp) / ((n : ℝ) + 1) := mul_div_mul_right _ _ hp_ne
      exact hpow_step.trans (hmul_pow ▸ hpoch_q.trans (le_of_eq hsimp))
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N2, hN2⟩ := exists_nat_gt ((C_u ^ q * Cp) / ε ^ q)
    refine ⟨max N0 N2, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have h1 := hbd_pow n (le_trans (le_max_left N0 N2) hn)
    have h2 : (C_u ^ q * Cp) / ε ^ q < (n : ℝ) + 1 := by
      have hn2 : (N2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right N0 N2) hn)
      linarith
    have h3 : (C_u ^ q * Cp) / ((n : ℝ) + 1) < ε ^ q := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ (pow_pos hε q)] at h2
      linarith
    have h4 : |c63_fwdDiff^[d] (c21_X b) n| ^ q < ε ^ q := lt_of_le_of_lt h1 h3
    by_contra hge
    push Not at hge
    exact not_lt_of_ge (pow_le_pow_left₀ (le_of_lt hε) hge q) h4
  have hgrow : ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, c21_X b n ≤ C * ((n : ℝ) + 1) ^ (d - 1) := by
    rintro ⟨C, hC_nn, hC⟩
    set m : ℕ := d - 1
    obtain ⟨q0, hq0⟩ := exists_nat_gt (1 / (c - (m : ℝ)))
    set q' : ℕ := q0 + 1
    have hq'_gt : 1 < (q' : ℝ) * (c - (m : ℝ)) := by
      have hcm : 0 < c - (m : ℝ) := sub_pos.mpr hm_lt_c
      have hq0_lt : (q0 : ℝ) < (q' : ℝ) := by dsimp only [q']; push_cast; linarith
      have h1 : 1 / (c - (m : ℝ)) < (q' : ℝ) := lt_trans hq0 hq0_lt
      rwa [div_lt_iff₀ hcm] at h1
    set p' : ℕ := m * q' + 1
    have hqp' : (p' : ℝ) < (q' : ℝ) * c := by
      rw [mul_sub] at hq'_gt
      have hp'_cast : (p' : ℝ) = (q' : ℝ) * (m : ℝ) + 1 := by
        dsimp only [p']; push_cast; ring
      linarith
    obtain ⟨Clo, hClo_pos, hClo⟩ := c63_poly_le_poch_pow hc_nn hqp'
    set K0 : ℝ := (A_lo / (1 + c)) ^ q' * Clo
    have hK0_pos : 0 < K0 := by positivity
    obtain ⟨N3, hN3⟩ := exists_nat_gt (C ^ q' / K0)
    set n : ℕ := max N0 N3
    have hn0 : N0 ≤ n := le_max_left N0 N3
    have hpoch_nn : 0 ≤ c63_poch c n := le_of_lt (c63_poch_pos hc_nn n)
    have hX0_ge : c63_poch c n / (1 + c) ≤ c63_X0 c n := by
      rw [c63_X0_eq_sub hc_nn n]
      have hden_pos : 0 < (n : ℝ) + 1 + c := by positivity
      have hfac : c63_poch c n - c * (c63_poch c n * (1 / ((n : ℝ) + 1 + c))) =
          c63_poch c n * (((n : ℝ) + 1) / ((n : ℝ) + 1 + c)) := by
        have hne : (n : ℝ) + 1 + c ≠ 0 := ne_of_gt hden_pos
        field_simp [hne]; ring
      rw [hfac, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ hpoch_nn
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hden_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hX_ge : (A_lo / (1 + c)) * c63_poch c n ≤ C * ((n : ℝ) + 1) ^ m := by
      have h1 : (A_lo / (1 + c)) * c63_poch c n ≤ A n * c63_X0 c n := by
        calc (A_lo / (1 + c)) * c63_poch c n
            = A_lo * (c63_poch c n / (1 + c)) := by ring
          _ ≤ A n * c63_X0 c n :=
              mul_le_mul (hAbd n hn0).1 hX0_ge (by positivity)
                (le_trans (le_of_lt hAlo) (hAbd n hn0).1)
      exact h1.trans ((hXeq n) ▸ hC n)
    have hpow_le : ((A_lo / (1 + c)) * c63_poch c n) ^ q' ≤ (C * ((n : ℝ) + 1) ^ m) ^ q' :=
      pow_le_pow_left₀ (by positivity) hX_ge q'
    rw [mul_pow, mul_pow, ← pow_mul] at hpow_le
    have hlow : K0 * ((n : ℝ) + 1) ^ p' ≤ (A_lo / (1 + c)) ^ q' * (c63_poch c n) ^ q' := by
      calc K0 * ((n : ℝ) + 1) ^ p'
          = (A_lo / (1 + c)) ^ q' * (Clo * ((n : ℝ) + 1) ^ p') := by dsimp only [K0]; ring
        _ ≤ (A_lo / (1 + c)) ^ q' * (c63_poch c n) ^ q' :=
            mul_le_mul_of_nonneg_left (hClo n) (by positivity)
    have hcomb : (K0 * ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ (m * q') ≤
        C ^ q' * ((n : ℝ) + 1) ^ (m * q') := by
      have h1 := hlow.trans hpow_le
      dsimp only [p'] at h1
      rw [pow_succ] at h1
      calc (K0 * ((n : ℝ) + 1)) * ((n : ℝ) + 1) ^ (m * q')
          = K0 * (((n : ℝ) + 1) ^ (m * q') * ((n : ℝ) + 1)) := by ring
        _ ≤ C ^ q' * ((n : ℝ) + 1) ^ (m * q') := h1
    have hmq_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ (m * q') := by positivity
    have hlin : K0 * ((n : ℝ) + 1) ≤ C ^ q' := le_of_mul_le_mul_right hcomb hmq_pos
    have hgt : C ^ q' < K0 * ((n : ℝ) + 1) := by
      have hn3 : (N3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right N0 N3)
      have h1 : C ^ q' / K0 < (n : ℝ) + 1 := by linarith
      rwa [div_lt_iff₀ hK0_pos, mul_comm] at h1
    linarith
  exact c63_irrational_of_fwdDiff_not_poly b hpos hlim hd hdiff hgrow

private lemma c68_poch_nat_le_and_fwdDiff_X0_bounds (m n : ℕ) :
    c63_poch (m : ℝ) n ≤ ((m : ℝ) + 1) ^ m * ((n : ℝ) + 1) ^ m ∧
    ((m : ℝ) * ((m + 1).factorial : ℝ)) / (((2 * (m : ℝ) + 2) * ((n : ℝ) + 1)) ^ (m + 2)) ≤
      c63_fwdDiff^[m + 1] (c63_X0 (m : ℝ)) n ∧
    c63_fwdDiff^[m + 1] (c63_X0 (m : ℝ)) n ≤
      ((m : ℝ) * ((m + 1).factorial : ℝ)) / ((n : ℝ) + 1) ^ (m + 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [c65_poch_nat_eq]
    have hfact : (1 : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hprod_nn : 0 ≤ ∏ j ∈ Finset.range m, ((n : ℝ) + 1 + (j : ℝ)) :=
      Finset.prod_nonneg (fun j _ => by positivity)
    calc
      (∏ j ∈ Finset.range m, ((n : ℝ) + 1 + (j : ℝ))) / (m.factorial : ℝ)
          ≤ ∏ j ∈ Finset.range m, ((n : ℝ) + 1 + (j : ℝ)) := div_le_self hprod_nn hfact
      _ ≤ ∏ _j ∈ Finset.range m, (((m : ℝ) + 1) * ((n : ℝ) + 1)) := by
            gcongr with j hj
            have hjm : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
            nlinarith
      _ = ((m : ℝ) + 1) ^ m * ((n : ℝ) + 1) ^ m := by
            rw [Finset.prod_const, Finset.card_range, mul_pow]
  · rw [c67_toy_fwdDiff_X0_integer_exact]
    have hnum : 0 ≤ (m : ℝ) * ((m + 1).factorial : ℝ) := by positivity
    have hD_pos : 0 < ∏ i ∈ Finset.range (m + 2), ((n : ℝ) + 1 + (m : ℝ) + (i : ℝ)) :=
      Finset.prod_pos (fun i _ => by positivity)
    have hD_ub :
        ∏ i ∈ Finset.range (m + 2), ((n : ℝ) + 1 + (m : ℝ) + (i : ℝ)) ≤
          ((2 * (m : ℝ) + 2) * ((n : ℝ) + 1)) ^ (m + 2) := by
      calc
        ∏ i ∈ Finset.range (m + 2), ((n : ℝ) + 1 + (m : ℝ) + (i : ℝ))
            ≤ ∏ _i ∈ Finset.range (m + 2), ((2 * (m : ℝ) + 2) * ((n : ℝ) + 1)) := by
              gcongr with i hi
              have him : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              have himR : (i : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast him
              nlinarith
        _ = ((2 * (m : ℝ) + 2) * ((n : ℝ) + 1)) ^ (m + 2) := by
              rw [Finset.prod_const, Finset.card_range]
    exact div_le_div_of_nonneg_left hnum hD_pos hD_ub
  · rw [c67_toy_fwdDiff_X0_integer_exact]
    have hnum : 0 ≤ (m : ℝ) * ((m + 1).factorial : ℝ) := by positivity
    have hpow_pos : 0 < ((n : ℝ) + 1) ^ (m + 2) := by positivity
    have hD_lb :
        ((n : ℝ) + 1) ^ (m + 2) ≤
          ∏ i ∈ Finset.range (m + 2), ((n : ℝ) + 1 + (m : ℝ) + (i : ℝ)) := by
      calc
        ((n : ℝ) + 1) ^ (m + 2)
            = ∏ _i ∈ Finset.range (m + 2), (((n : ℝ) + 1) + 0 + 0) := by
              simp [Finset.prod_const, Finset.card_range]
        _ ≤ ∏ i ∈ Finset.range (m + 2), (((n : ℝ) + 1) + (m : ℝ) + (i : ℝ)) := by
              gcongr <;> positivity
    exact div_le_div_of_nonneg_left hnum hpow_pos hD_lb

private lemma c68_irrational_of_integer_harmonic_perturbation (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    {m N1 : ℕ} (hm : 1 ≤ m) {C_e : ℝ} (hCe : 0 ≤ C_e)
    (herr : ∀ n ≥ N1, |c57_eps b n - (m : ℝ) / ((n : ℝ) + 1)| ≤ C_e / ((n : ℝ) + 1) ^ (2 * m + 3)) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  obtain ⟨A, N0, A_lo, A_hi, C_A, hAlo, hCA, hXeq, hAbnd, hAdiff⟩ :=
    c66_harmonic_factor_bounds b hpos (Nat.cast_nonneg m) hCe (by omega : 2 ≤ 2 * m + 3) herr
  obtain ⟨C_tail, hCtail, htail⟩ :=
    c67_fwdDiff_mul_X0_leibniz_tail (d := m + 1) (Nat.cast_nonneg m) hCA hAdiff
  have hXfn : (fun k => A k * c63_X0 (m : ℝ) k) = c21_X b := funext (fun k => (hXeq k).symm)
  rw [hXfn] at htail
  set C_err : ℝ := C_tail * ((m : ℝ) + 1) ^ m
  set C_lo : ℝ := ((m : ℝ) * ((m + 1).factorial : ℝ)) / (2 * (m : ℝ) + 2) ^ (m + 2)
  set C_hi : ℝ := (m : ℝ) * ((m + 1).factorial : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hClo_pos : 0 < C_lo := by positivity
  have hCerr_nn : 0 ≤ C_err := by positivity
  have hChi_nn : 0 ≤ C_hi := by positivity
  have hAhi_nn : 0 ≤ A_hi := le_trans hAlo.le (le_trans (hAbnd N0 le_rfl).1 (hAbnd N0 le_rfl).2)
  have htail_simp : ∀ n ≥ N0,
      |c63_fwdDiff^[m + 1] (c21_X b) n - A n * c63_fwdDiff^[m + 1] (c63_X0 (m : ℝ)) n| ≤
        C_err / ((n : ℝ) + 1) ^ (m + 3) := by
    intro n hn
    have hpoch := (c68_poch_nat_le_and_fwdDiff_X0_bounds m n).1
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc
      |c63_fwdDiff^[m + 1] (c21_X b) n - A n * c63_fwdDiff^[m + 1] (c63_X0 (m : ℝ)) n|
          ≤ C_tail * c63_poch (m : ℝ) n / ((n : ℝ) + 1) ^ (2 * m + 3) := htail n hn
      _ ≤ C_tail * (((m : ℝ) + 1) ^ m * ((n : ℝ) + 1) ^ m) / ((n : ℝ) + 1) ^ (2 * m + 3) := by
            gcongr
      _ = C_err / ((n : ℝ) + 1) ^ (m + 3) := by
            have hpow : ((n : ℝ) + 1) ^ (2 * m + 3) =
                ((n : ℝ) + 1) ^ m * ((n : ℝ) + 1) ^ (m + 3) := by
              rw [← pow_add]; congr 1; omega
            rw [hpow]
            have hpm : ((n : ℝ) + 1) ^ m ≠ 0 := by positivity
            have hpm3 : ((n : ℝ) + 1) ^ (m + 3) ≠ 0 := by positivity
            dsimp only [C_err]
            field_simp [hpm, hpm3]
  have hX0_bounds : ∀ n : ℕ,
      C_lo / ((n : ℝ) + 1) ^ (m + 2) ≤ c63_fwdDiff^[m + 1] (c63_X0 (m : ℝ)) n ∧
      c63_fwdDiff^[m + 1] (c63_X0 (m : ℝ)) n ≤ C_hi / ((n : ℝ) + 1) ^ (m + 2) := by
    intro n
    have hb := c68_poch_nat_le_and_fwdDiff_X0_bounds m n
    refine ⟨?_, hb.2.2⟩
    have hlo_eq : C_lo / ((n : ℝ) + 1) ^ (m + 2) =
        ((m : ℝ) * ((m + 1).factorial : ℝ)) /
          (((2 * (m : ℝ) + 2) * ((n : ℝ) + 1)) ^ (m + 2)) := by
      dsimp only [C_lo]
      rw [mul_pow, div_div]
    rw [hlo_eq]
    exact hb.2.1
  have hdiff : Filter.Tendsto (fun n => c63_fwdDiff^[m + 1] (c21_X b) n) Filter.atTop (nhds 0) := by
    have ht_pow : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (m + 2)) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by omega : m + 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht_ub : Filter.Tendsto (fun n : ℕ => (C_err + A_hi * C_hi) / ((n : ℝ) + 1) ^ (m + 2))
        Filter.atTop (nhds 0) := tendsto_const_nhds.div_atTop ht_pow
    refine squeeze_zero_norm' ?_ ht_ub
    filter_upwards [Filter.eventually_ge_atTop N0] with n hn
    rw [Real.norm_eq_abs]
    have hA_nn : 0 ≤ A n := le_trans hAlo.le (hAbnd n hn).1
    have hX0_nn : 0 ≤ c63_fwdDiff^[m + 1] (c63_X0 (m : ℝ)) n :=
      le_trans (by positivity) (hX0_bounds n).1
    have h1 : |c63_fwdDiff^[m + 1] (c21_X b) n| ≤
        |c63_fwdDiff^[m + 1] (c21_X b) n - A n * c63_fwdDiff^[m + 1] (c63_X0 (m : ℝ)) n| +
        |A n * c63_fwdDiff^[m + 1] (c63_X0 (m : ℝ)) n| := by
      simpa [sub_add_cancel] using abs_add_le
        (c63_fwdDiff^[m + 1] (c21_X b) n - A n * c63_fwdDiff^[m + 1] (c63_X0 (m : ℝ)) n)
        (A n * c63_fwdDiff^[m + 1] (c63_X0 (m : ℝ)) n)
    have h2 : |A n * c63_fwdDiff^[m + 1] (c63_X0 (m : ℝ)) n| ≤
        A_hi * C_hi / ((n : ℝ) + 1) ^ (m + 2) := by
      rw [abs_of_nonneg (mul_nonneg hA_nn hX0_nn), mul_div_assoc]
      exact mul_le_mul (hAbnd n hn).2 (hX0_bounds n).2 hX0_nn hAhi_nn
    have h3 : C_err / ((n : ℝ) + 1) ^ (m + 3) ≤ C_err / ((n : ℝ) + 1) ^ (m + 2) := by
      have hle : ((n : ℝ) + 1) ^ (m + 2) ≤ ((n : ℝ) + 1) ^ (m + 3) := by
        have h1le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact pow_le_pow_right₀ h1le (by omega)
      exact div_le_div_of_nonneg_left hCerr_nn (by positivity) hle
    calc
      |c63_fwdDiff^[m + 1] (c21_X b) n|
          ≤ C_err / ((n : ℝ) + 1) ^ (m + 3) + A_hi * C_hi / ((n : ℝ) + 1) ^ (m + 2) := by
            linarith [htail_simp n hn]
      _ ≤ C_err / ((n : ℝ) + 1) ^ (m + 2) + A_hi * C_hi / ((n : ℝ) + 1) ^ (m + 2) := by
            linarith
      _ = (C_err + A_hi * C_hi) / ((n : ℝ) + 1) ^ (m + 2) := by ring
  refine c63_irrational_of_fwdDiff_not_superpoly b hpos hlim (by omega : 1 ≤ m + 1) hdiff ?_
  refine ⟨m + 2, fun htend => ?_⟩
  set N2 : ℕ := max N0 (Nat.ceil (2 * C_err / (A_lo * C_lo)))
  have hge : ∀ᶠ n : ℕ in Filter.atTop,
      A_lo * C_lo / 2 ≤ ((n : ℝ) + 1) ^ (m + 2) * c63_fwdDiff^[m + 1] (c21_X b) n := by
    filter_upwards [Filter.eventually_ge_atTop N2] with n hn
    have hn0 : N0 ≤ n := le_trans (le_max_left _ _) hn
    have hn_ceil : 2 * C_err / (A_lo * C_lo) ≤ (n : ℝ) + 1 := by
      have h1 : (Nat.ceil (2 * C_err / (A_lo * C_lo)) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hn
      linarith [Nat.le_ceil (2 * C_err / (A_lo * C_lo))]
    have hlow_err : C_err / ((n : ℝ) + 1) ≤ A_lo * C_lo / 2 := by
      have hAC_pos : 0 < A_lo * C_lo := mul_pos hAlo hClo_pos
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hn1_pos]
      have hmul := mul_le_mul_of_nonneg_left hn_ceil hAC_pos.le
      have hsimp : A_lo * C_lo * (2 * C_err / (A_lo * C_lo)) = 2 * C_err := by
        field_simp [hAC_pos.ne']
      linarith
    have hmain : A_lo * C_lo / ((n : ℝ) + 1) ^ (m + 2) ≤
        A n * c63_fwdDiff^[m + 1] (c63_X0 (m : ℝ)) n := by
      rw [mul_div_assoc]
      exact mul_le_mul (hAbnd n hn0).1 (hX0_bounds n).1 (by positivity) (le_trans hAlo.le (hAbnd n hn0).1)
    have hsub := (abs_sub_le_iff.mp (htail_simp n hn0)).2
    have hlb : A_lo * C_lo / ((n : ℝ) + 1) ^ (m + 2) - C_err / ((n : ℝ) + 1) ^ (m + 3) ≤
        c63_fwdDiff^[m + 1] (c21_X b) n := by linarith
    have hpow_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ (m + 2) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hlb hpow_pos.le
    have hident : ((n : ℝ) + 1) ^ (m + 2) *
        (A_lo * C_lo / ((n : ℝ) + 1) ^ (m + 2) - C_err / ((n : ℝ) + 1) ^ (m + 3)) =
        A_lo * C_lo - C_err / ((n : ℝ) + 1) := by
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hpow_eq : ((n : ℝ) + 1) ^ (m + 3) = ((n : ℝ) + 1) ^ (m + 2) * ((n : ℝ) + 1) := by
        rw [pow_succ]
      rw [hpow_eq]
      field_simp [hne]
    linarith
  have hle0 : A_lo * C_lo / 2 ≤ 0 := ge_of_tendsto htend hge
  have hpos_half : 0 < A_lo * C_lo / 2 := by positivity
  linarith

private lemma c68_irrational_of_harmonic_perturbation_all_real (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    {c C_e : ℝ} (hCe : 0 ≤ C_e) {d_err N1 : ℕ} (hd : 2 * Nat.floor (max c 0) + 3 ≤ d_err)
    (herr : ∀ n ≥ N1, |c57_eps b n - c / ((n : ℝ) + 1)| ≤ C_e / ((n : ℝ) + 1) ^ d_err) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  by_cases hc : c ≤ 0
  · have hd3 : 3 ≤ d_err := by omega
    refine c61_irrational_of_subharmonic_upper_envelope b hpos hlim
      (c := 1 / 2) (M := |c| + C_e) (by norm_num) (by positivity) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (max N1 (Nat.ceil (2 * C_e)))] with n hn
      have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
      have hn_ceil : 2 * C_e ≤ (n : ℝ) + 1 := by
        have h1 : (Nat.ceil (2 * C_e) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast le_trans (le_max_right _ _) hn
        linarith [Nat.le_ceil (2 * C_e)]
      have h1le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpow2 : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ d_err :=
        pow_le_pow_right₀ h1le (by omega)
      have hdiff := (abs_sub_le_iff.mp (herr n hn1)).1
      have hdiv_le : C_e / ((n : ℝ) + 1) ^ d_err ≤ C_e / ((n : ℝ) + 1) ^ 2 :=
        div_le_div_of_nonneg_left hCe (by positivity) hpow2
      have hc_div : c / ((n : ℝ) + 1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc (by positivity)
      have hsq : C_e / ((n : ℝ) + 1) ^ 2 ≤ (1 / 2 : ℝ) / ((n : ℝ) + 1) := by
        have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [div_le_div_iff₀ (by positivity) hnpos]
        nlinarith
      linarith
    · filter_upwards [Filter.eventually_ge_atTop N1] with n hn
      have h1le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpow1 : ((n : ℝ) + 1) ^ 1 ≤ ((n : ℝ) + 1) ^ d_err :=
        pow_le_pow_right₀ h1le (by omega)
      have hdiv_le : C_e / ((n : ℝ) + 1) ^ d_err ≤ C_e / ((n : ℝ) + 1) := by
        simpa [pow_one] using div_le_div_of_nonneg_left hCe (by positivity) hpow1
      have htri : |c57_eps b n| ≤
          |c57_eps b n - c / ((n : ℝ) + 1)| + |c / ((n : ℝ) + 1)| := by
        simpa [sub_add_cancel] using abs_add_le (c57_eps b n - c / ((n : ℝ) + 1)) (c / ((n : ℝ) + 1))
      have habs_c : |c / ((n : ℝ) + 1)| = |c| / ((n : ℝ) + 1) := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      calc
        |c57_eps b n| ≤ C_e / ((n : ℝ) + 1) ^ d_err + |c| / ((n : ℝ) + 1) := by
          linarith [herr n hn]
        _ ≤ C_e / ((n : ℝ) + 1) + |c| / ((n : ℝ) + 1) := by linarith
        _ = (|c| + C_e) / ((n : ℝ) + 1) := by ring
  · push Not at hc
    by_cases hint : ∃ m : ℕ, c = (m : ℝ)
    · obtain ⟨m, rfl⟩ := hint
      have hm : 1 ≤ m := by
        have hm0 : 0 < m := by exact_mod_cast hc
        omega
      have hdm : 2 * m + 3 ≤ d_err := by
        rw [max_eq_left (Nat.cast_nonneg m), Nat.floor_natCast] at hd
        exact hd
      refine c68_irrational_of_integer_harmonic_perturbation b hpos hlim hm hCe (N1 := N1) ?_
      intro n hn
      have h1le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpow : ((n : ℝ) + 1) ^ (2 * m + 3) ≤ ((n : ℝ) + 1) ^ d_err :=
        pow_le_pow_right₀ h1le hdm
      exact le_trans (herr n hn) (div_le_div_of_nonneg_left hCe (by positivity) hpow)
    · push Not at hint
      rw [max_eq_left hc.le] at hd
      exact c67_irrational_of_noninteger_harmonic_perturbation b hpos hlim hc hint hCe
        (by omega : 2 ≤ d_err) (by omega : Nat.floor c + 1 ≤ d_err) herr

private lemma c68_irrational_of_harmonic_floor_all_real (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n) (c : ℝ)
    (hfloor : ∀ᶠ n in Filter.atTop,
      b n = Nat.floor ((2 : ℝ) ^ (2 ^ n) * (1 + c / ((n : ℝ) + 1)))) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  obtain ⟨N_f, hNf⟩ := Filter.eventually_atTop.mp hfloor
  set d_err : ℕ := 2 * Nat.floor (max c 0) + 3
  set N1 : ℕ := max (max N_f (max 4 d_err)) (Nat.ceil |c|)
  have herr : ∀ n ≥ N1,
      |c57_eps b n - c / ((n : ℝ) + 1)| ≤ (1 : ℝ) / ((n : ℝ) + 1) ^ d_err := by
    intro n hn
    have hn_f : N_f ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn4 : 4 ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hn
    have hnd : d_err ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hn
    have hnc : |c| ≤ (n : ℝ) + 1 := by
      have h1 : (Nat.ceil |c| : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hn
      linarith [Nat.le_ceil |c|]
    have hS_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
    have hy_nn : 0 ≤ 1 + c / ((n : ℝ) + 1) := by
      have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hneg : -((n : ℝ) + 1) ≤ c := by linarith [(abs_le.mp hnc).1]
      have hdiv : -1 ≤ c / ((n : ℝ) + 1) := by
        rw [le_div_iff₀ hnpos]
        linarith
      linarith
    have hbn_eq : b n = Nat.floor ((2 : ℝ) ^ (2 ^ n) * (1 + c / ((n : ℝ) + 1))) := hNf n hn_f
    have hfl_le : (b n : ℝ) ≤ (2 : ℝ) ^ (2 ^ n) * (1 + c / ((n : ℝ) + 1)) := by
      rw [hbn_eq]
      exact Nat.floor_le (mul_nonneg hS_pos.le hy_nn)
    have hfl_lt : (2 : ℝ) ^ (2 ^ n) * (1 + c / ((n : ℝ) + 1)) < (b n : ℝ) + 1 := by
      rw [hbn_eq]
      exact Nat.lt_floor_add_one _
    have hdiv_ub : (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) ≤ 1 + c / ((n : ℝ) + 1) :=
      (div_le_iff₀ hS_pos).mpr (by linarith)
    have hdiv_lb : 1 + c / ((n : ℝ) + 1) - 1 / (2 : ℝ) ^ (2 ^ n) ≤
        (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hS_pos]
      linarith
    have hdiff_eq : c57_eps b n - c / ((n : ℝ) + 1) =
        (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - (1 + c / ((n : ℝ) + 1)) := by
      change ((b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - 1) - c / ((n : ℝ) + 1) = _
      ring
    have habs_exp : |c57_eps b n - c / ((n : ℝ) + 1)| ≤ 1 / (2 : ℝ) ^ (2 ^ n) := by
      rw [hdiff_eq, abs_le]
      constructor <;> linarith
    have hnat_pow : (n + 1) ^ d_err ≤ 2 ^ (2 ^ n) := by
      calc
        (n + 1) ^ d_err ≤ (2 ^ n) ^ d_err := Nat.pow_le_pow_left (c63_nat_add_one_le_two_pow n) d_err
        _ = 2 ^ (n * d_err) := (Nat.pow_mul 2 n d_err).symm
        _ ≤ 2 ^ (2 ^ n) := by
              refine Nat.pow_le_pow_right (by norm_num) ?_
              have hmul : n * d_err ≤ n ^ 2 := by
                rw [sq]
                exact Nat.mul_le_mul_left n hnd
              exact le_trans hmul (c63_nat_sq_le_two_pow n hn4)
    have hreal_pow : ((n : ℝ) + 1) ^ d_err ≤ (2 : ℝ) ^ (2 ^ n) := by
      exact_mod_cast hnat_pow
    exact le_trans habs_exp (div_le_div_of_nonneg_left zero_le_one (by positivity) hreal_pow)
  have hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1) := by
    rw [← tendsto_sub_nhds_zero_iff]
    have ht_ub : Filter.Tendsto (fun n : ℕ => (1 + |c|) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero_norm' ?_ ht_ub
    filter_upwards [Filter.eventually_ge_atTop N1] with n hn
    rw [Real.norm_eq_abs]
    have h1le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow1 : ((n : ℝ) + 1) ^ 1 ≤ ((n : ℝ) + 1) ^ d_err :=
      pow_le_pow_right₀ h1le (by omega)
    have hdiv1 : (1 : ℝ) / ((n : ℝ) + 1) ^ d_err ≤ 1 / ((n : ℝ) + 1) := by
      simpa [pow_one] using div_le_div_of_nonneg_left zero_le_one (by positivity) hpow1
    have htri : |c57_eps b n| ≤
        |c57_eps b n - c / ((n : ℝ) + 1)| + |c / ((n : ℝ) + 1)| := by
      simpa [sub_add_cancel] using abs_add_le (c57_eps b n - c / ((n : ℝ) + 1)) (c / ((n : ℝ) + 1))
    have habs_c : |c / ((n : ℝ) + 1)| = |c| / ((n : ℝ) + 1) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    change |c57_eps b n| ≤ (1 + |c|) / ((n : ℝ) + 1)
    calc
      |c57_eps b n| ≤ 1 / ((n : ℝ) + 1) ^ d_err + |c| / ((n : ℝ) + 1) := by
        linarith [herr n hn]
      _ ≤ 1 / ((n : ℝ) + 1) + |c| / ((n : ℝ) + 1) := by linarith
      _ = (1 + |c|) / ((n : ℝ) + 1) := by ring
  exact c68_irrational_of_harmonic_perturbation_all_real b hpos hlim zero_le_one le_rfl herr

private lemma c68_irrational_of_harmonic_exp_err_all_real (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n) (c : ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (herr_exp : ∀ᶠ n in Filter.atTop,
      |(b n : ℝ) - (2 : ℝ) ^ (2 ^ n) * (1 + c / ((n : ℝ) + 1))| ≤ C * (2 : ℝ) ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  obtain ⟨N_f, hNf⟩ := Filter.eventually_atTop.mp herr_exp
  set d_err : ℕ := 2 * Nat.floor (max c 0) + 3
  set N1 : ℕ := max N_f (max 4 (d_err + 1))
  have herr : ∀ n ≥ N1,
      |c57_eps b n - c / ((n : ℝ) + 1)| ≤ C / ((n : ℝ) + 1) ^ d_err := by
    intro n hn
    have hn_f : N_f ≤ n := le_trans (le_max_left _ _) hn
    have hn4 : 4 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hnd : d_err + 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hS_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
    have hpow_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ d_err := by positivity
    have hdiff_eq : c57_eps b n - c / ((n : ℝ) + 1) =
        ((b n : ℝ) - (2 : ℝ) ^ (2 ^ n) * (1 + c / ((n : ℝ) + 1))) / (2 : ℝ) ^ (2 ^ n) := by
      change ((b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - 1) - c / ((n : ℝ) + 1) = _
      rw [eq_div_iff hS_pos.ne']
      have hcancel : (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (2 ^ n) = (b n : ℝ) :=
        div_mul_cancel₀ _ hS_pos.ne'
      linarith [show (((b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - 1) - c / ((n : ℝ) + 1)) * (2 : ℝ) ^ (2 ^ n) =
        (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) * (2 : ℝ) ^ (2 ^ n) -
          (2 : ℝ) ^ (2 ^ n) * (1 + c / ((n : ℝ) + 1)) by ring]
    have habs_exp : |c57_eps b n - c / ((n : ℝ) + 1)| ≤ C * (2 : ℝ) ^ n / (2 : ℝ) ^ (2 ^ n) := by
      rw [hdiff_eq, abs_div, abs_of_pos hS_pos]
      exact div_le_div_of_nonneg_right (hNf n hn_f) hS_pos.le
    have hnat_pow : (n + 1) ^ d_err * 2 ^ n ≤ 2 ^ (2 ^ n) := by
      calc
        (n + 1) ^ d_err * 2 ^ n
            ≤ (2 ^ n) ^ d_err * 2 ^ n :=
              Nat.mul_le_mul_right (2 ^ n) (Nat.pow_le_pow_left (c63_nat_add_one_le_two_pow n) d_err)
        _ = 2 ^ (n * d_err) * 2 ^ n := by rw [← Nat.pow_mul]
        _ = 2 ^ (n * d_err + n) := (Nat.pow_add 2 (n * d_err) n).symm
        _ ≤ 2 ^ (2 ^ n) := by
              refine Nat.pow_le_pow_right (by norm_num) ?_
              have hmul : n * d_err + n ≤ n ^ 2 := by
                have h1 : n * d_err + n = n * (d_err + 1) := by ring
                rw [h1, sq]
                exact Nat.mul_le_mul_left n hnd
              exact le_trans hmul (c63_nat_sq_le_two_pow n hn4)
    have hreal_pow : ((n : ℝ) + 1) ^ d_err * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 ^ n) := by
      exact_mod_cast hnat_pow
    have hdiv_bound : C * (2 : ℝ) ^ n / (2 : ℝ) ^ (2 ^ n) ≤ C / ((n : ℝ) + 1) ^ d_err := by
      rw [div_le_div_iff₀ hS_pos hpow_pos]
      have hmul := mul_le_mul_of_nonneg_left hreal_pow hC
      linarith [show C * (2 : ℝ) ^ n * ((n : ℝ) + 1) ^ d_err =
        C * (((n : ℝ) + 1) ^ d_err * (2 : ℝ) ^ n) by ring]
    exact le_trans habs_exp hdiv_bound
  have hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1) := by
    rw [← tendsto_sub_nhds_zero_iff]
    have ht_ub : Filter.Tendsto (fun n : ℕ => (C + |c|) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero_norm' ?_ ht_ub
    filter_upwards [Filter.eventually_ge_atTop N1] with n hn
    rw [Real.norm_eq_abs]
    have h1le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow1 : ((n : ℝ) + 1) ^ 1 ≤ ((n : ℝ) + 1) ^ d_err :=
      pow_le_pow_right₀ h1le (by omega)
    have hdiv1 : C / ((n : ℝ) + 1) ^ d_err ≤ C / ((n : ℝ) + 1) := by
      simpa [pow_one] using div_le_div_of_nonneg_left hC (by positivity) hpow1
    have htri : |c57_eps b n| ≤
        |c57_eps b n - c / ((n : ℝ) + 1)| + |c / ((n : ℝ) + 1)| := by
      simpa [sub_add_cancel] using abs_add_le (c57_eps b n - c / ((n : ℝ) + 1)) (c / ((n : ℝ) + 1))
    have habs_c : |c / ((n : ℝ) + 1)| = |c| / ((n : ℝ) + 1) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    change |c57_eps b n| ≤ (C + |c|) / ((n : ℝ) + 1)
    calc
      |c57_eps b n| ≤ C / ((n : ℝ) + 1) ^ d_err + |c| / ((n : ℝ) + 1) := by
        linarith [herr n hn]
      _ ≤ C / ((n : ℝ) + 1) + |c| / ((n : ℝ) + 1) := by linarith
      _ = (C + |c|) / ((n : ℝ) + 1) := by ring
  exact c68_irrational_of_harmonic_perturbation_all_real b hpos hlim hC le_rfl herr

private lemma c68_irrational_of_harmonic_ceil_all_real (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n) (c : ℝ)
    (hceil : ∀ᶠ n in Filter.atTop,
      b n = Nat.ceil ((2 : ℝ) ^ (2 ^ n) * (1 + c / ((n : ℝ) + 1)))) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  refine c68_irrational_of_harmonic_exp_err_all_real b hpos c zero_le_one ?_
  filter_upwards [hceil, Filter.eventually_ge_atTop (Nat.ceil |c|)] with n hbn hn
  have hnc : |c| ≤ (n : ℝ) + 1 := by
    have h1 : (Nat.ceil |c| : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Nat.le_ceil |c|]
  have hS_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
  have hy_nn : 0 ≤ 1 + c / ((n : ℝ) + 1) := by
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hneg : -((n : ℝ) + 1) ≤ c := by linarith [(abs_le.mp hnc).1]
    have hdiv : -1 ≤ c / ((n : ℝ) + 1) := by
      rw [le_div_iff₀ hnpos]
      linarith
    linarith
  have hce_le : (2 : ℝ) ^ (2 ^ n) * (1 + c / ((n : ℝ) + 1)) ≤ (b n : ℝ) := by
    rw [hbn]
    exact Nat.le_ceil _
  have hce_lt : (b n : ℝ) < (2 : ℝ) ^ (2 ^ n) * (1 + c / ((n : ℝ) + 1)) + 1 := by
    rw [hbn]
    exact Nat.ceil_lt_add_one (mul_nonneg hS_pos.le hy_nn)
  have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.zero_le n)
  rw [abs_le]
  constructor <;> linarith

private lemma c69_P_ratio_shift_tendsto_one (b u v : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = v n * b n / Nat.gcd (u n * b n - v n) (v n * b n)) :
    Filter.Tendsto
      (fun n => ((b n : ℝ) ^ 2 / (b (n + 1) : ℝ) -
        (c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ)) * (2 : ℝ) ^ (2 ^ n))
      Filter.atTop (nhds 1) := by
  have hP_ratio := c5_P_ratio_tendsto_one b u v hpos hlim hu hv hsum hlt hu_step hv_step
  have hP_inv : Filter.Tendsto
      (fun n => (c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ)) Filter.atTop (nhds 1) := by
    have hinv := hP_ratio.inv₀ one_ne_zero
    simp only [inv_one] at hinv
    exact hinv.congr (fun n => by rw [inv_div])
  have hlim1 : Filter.Tendsto
      (fun n => (b (n + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (n + 1))) Filter.atTop (nhds 1) :=
    hlim.comp (Filter.tendsto_add_atTop_nat 1)
  have hP_inv1 : Filter.Tendsto
      (fun n => (c5_P b u v (n + 2) : ℝ) / (c5_P b u v (n + 1) : ℝ)) Filter.atTop (nhds 1) :=
    hP_inv.comp (Filter.tendsto_add_atTop_nat 1)
  have h2pow : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (2 ^ n)) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    have hle : n ≤ 2 ^ (2 ^ n) := le_trans (Nat.lt_two_pow_self.le) (Nat.lt_two_pow_self.le)
    exact_mod_cast hle
  have hb_atTop : Filter.Tendsto (fun n => (b n : ℝ)) Filter.atTop Filter.atTop := by
    have hmul := Filter.Tendsto.pos_mul_atTop zero_lt_one hlim h2pow
    refine hmul.congr (fun n => ?_)
    have h2ne : (2 : ℝ) ^ (2 ^ n) ≠ 0 := by positivity
    exact div_mul_cancel₀ _ h2ne
  have htail : Filter.Tendsto
      (fun n => 1 - ((c5_P b u v (n + 2) : ℝ) / (c5_P b u v (n + 1) : ℝ)) / (b n : ℝ))
      Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto
        (fun n => ((c5_P b u v (n + 2) : ℝ) / (c5_P b u v (n + 1) : ℝ)) / (b n : ℝ))
        Filter.atTop (nhds 0) :=
      Filter.Tendsto.div_atTop hP_inv1 hb_atTop
    simpa using tendsto_const_nhds.sub h0
  have hprod : Filter.Tendsto
      (fun n => (((b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) / ((b (n + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (n + 1)))) *
        ((c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ)) *
        (1 - ((c5_P b u v (n + 2) : ℝ) / (c5_P b u v (n + 1) : ℝ)) / (b n : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa using ((hlim.div hlim1 one_ne_zero).mul hP_inv).mul htail
  refine hprod.congr (fun n => ?_)
  have hb0 : (b n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos n).ne'
  have hb1 : (b (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos (n + 1)).ne'
  have hP0 : (c5_P b u v n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (c5_P_pos b u v hpos hu hv n).ne'
  have hP1 : (c5_P b u v (n + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (c5_P_pos b u v hpos hu hv (n + 1)).ne'
  have h2ne : (2 : ℝ) ^ (2 ^ n) ≠ 0 := by positivity
  have h2sq : (2 : ℝ) ^ (2 ^ (n + 1)) = ((2 : ℝ) ^ (2 ^ n)) ^ 2 := by
    rw [pow_succ, pow_mul, sq]
  have hrec := c5_P_second_order_rec b u v hpos hu hv hlt hu_step hv_step n
  have hrecR : (c5_P b u v (n + 2) : ℝ) + (b n : ℝ) ^ 2 * (c5_P b u v n : ℝ) =
      ((b (n + 1) : ℝ) + (b n : ℝ)) * (c5_P b u v (n + 1) : ℝ) := by exact_mod_cast hrec
  rw [h2sq]
  field_simp
  linarith

private lemma c69_P_ratio_rigidity_bounds (b u v : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = v n * b n / Nat.gcd (u n * b n - v n) (v n * b n)) :
    ∀ᶠ n in Filter.atTop,
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 ^ n))⁻¹ ≤
        (b n : ℝ) ^ 2 / (b (n + 1) : ℝ) - (c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ) ∧
      (b n : ℝ) ^ 2 / (b (n + 1) : ℝ) - (c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ) ≤
        2 * ((2 : ℝ) ^ (2 ^ n))⁻¹ := by
  have ht := c69_P_ratio_shift_tendsto_one b u v hpos hlim hu hv hsum hlt hu_step hv_step
  have hlo : ∀ᶠ n in Filter.atTop,
      (1 / 2 : ℝ) < ((b n : ℝ) ^ 2 / (b (n + 1) : ℝ) -
        (c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ)) * (2 : ℝ) ^ (2 ^ n) :=
    ht.eventually (Ioi_mem_nhds (by norm_num))
  have hhi : ∀ᶠ n in Filter.atTop,
      ((b n : ℝ) ^ 2 / (b (n + 1) : ℝ) -
        (c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ)) * (2 : ℝ) ^ (2 ^ n) < 2 :=
    ht.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hlo, hhi] with n h1 h2
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
  have h2inv : (0 : ℝ) < ((2 : ℝ) ^ (2 ^ n))⁻¹ := inv_pos.mpr h2pos
  constructor
  · have hmul := mul_le_mul_of_nonneg_right h1.le h2inv.le
    rwa [mul_inv_cancel_right₀ h2pos.ne'] at hmul
  · have hmul := mul_le_mul_of_nonneg_right h2.le h2inv.le
    rwa [mul_inv_cancel_right₀ h2pos.ne'] at hmul

private lemma c69_rat_sum_ratio_rigidity_bounds (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    (hrat : ¬ Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ))) :
    ∃ u v : ℕ → ℕ,
      (∀ n, 0 < u n) ∧ (∀ n, 0 < v n) ∧ (∀ n, Nat.Coprime (u n) (v n)) ∧
      (∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ)) ∧
      (∀ n, v n < u n * b n) ∧
      (∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n)) ∧
      (∀ n, v (n + 1) = v n * b n / Nat.gcd (u n * b n - v n) (v n * b n)) ∧
      (∀ᶠ n in Filter.atTop,
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 ^ n))⁻¹ ≤
          (b n : ℝ) ^ 2 / (b (n + 1) : ℝ) - (c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ) ∧
        (b n : ℝ) ^ 2 / (b (n + 1) : ℝ) - (c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ) ≤
          2 * ((2 : ℝ) ^ (2 ^ n))⁻¹) := by
  have hrat' : ∃ q : ℚ, (q : ℝ) = ∑' n : ℕ, (1 : ℝ) / (b n : ℝ) := by
    simpa [Irrational, Set.mem_range] using hrat
  rcases hrat' with ⟨q, hq⟩
  have hsumm := c2_summable_inv b hpos hlim
  rcases c2_reduced_tail_exists b hpos hsumm q hq.symm with
    ⟨u, v, hu, hv, hcop, hsum, hlt, hu_step, hv_step⟩
  exact ⟨u, v, hu, hv, hcop, hsum, hlt, hu_step, hv_step,
    c69_P_ratio_rigidity_bounds b u v hpos hlim hu hv hsum hlt hu_step hv_step⟩

private lemma c69_two_mul_inv_two_pow_two_pow_le_pow {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in Filter.atTop, 2 * ((2 : ℝ) ^ (2 ^ n))⁻¹ ≤ ρ ^ n := by
  have hsq : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h2k : 2 * k + 1 ≤ k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
        _ ≤ k ^ 2 + k ^ 2 := by omega
        _ = 2 * k ^ 2 := by ring
        _ ≤ 2 * 2 ^ k := by omega
        _ = 2 ^ (k + 1) := by ring
  obtain ⟨K, hK⟩ := exists_nat_gt ρ⁻¹
  have hK2 : ρ⁻¹ ≤ (2 : ℝ) ^ K := by
    have hlt : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  filter_upwards [Filter.eventually_ge_atTop (max 4 (K + 1))] with n hn
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hnK : K + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hexp : K * n + 1 ≤ 2 ^ n := by
    have h1 : K * n + 1 ≤ n ^ 2 := by nlinarith
    exact le_trans h1 (hsq n hn4)
  have hstep : 2 * (ρ⁻¹) ^ n ≤ (2 : ℝ) ^ (2 ^ n) := by
    calc 2 * (ρ⁻¹) ^ n ≤ 2 * ((2 : ℝ) ^ K) ^ n := by gcongr
      _ = (2 : ℝ) ^ (K * n + 1) := by rw [← pow_mul, pow_succ, mul_comm]
      _ ≤ (2 : ℝ) ^ (2 ^ n) := pow_le_pow_right₀ (by norm_num) hexp
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
  have hρn : (0 : ℝ) < ρ ^ n := by positivity
  rw [inv_pow] at hstep
  have hmul : 2 * (ρ ^ n)⁻¹ * ρ ^ n ≤ (2 : ℝ) ^ (2 ^ n) * ρ ^ n :=
    mul_le_mul_of_nonneg_right hstep hρn.le
  rw [mul_assoc, inv_mul_cancel₀ hρn.ne', mul_one] at hmul
  have hmul2 := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr h2pos.le)
  rwa [mul_assoc, mul_comm (ρ ^ n), ← mul_assoc, mul_inv_cancel₀ h2pos.ne', one_mul] at hmul2

private noncomputable def c69_kappa (b : ℕ → ℕ) (n : ℕ) : ℝ :=
  (b (n + 1) : ℝ) ^ 2 / (b (n + 2) : ℝ) - (b n : ℝ) ^ 2 / (b (n + 1) : ℝ)

private lemma c70_rat_floor_ratio_diff_bounds {r0 r1 A b0 b1 : ℝ}
    (hA : 16 ≤ A)
    (hθ0_lo : b0 ≤ A * r0) (hθ0_hi : A * r0 < b0 + 1)
    (hθ1_lo : b1 ≤ A ^ 2 * r1) (hθ1_hi : A ^ 2 * r1 < b1 + 1)
    (hb0_lo : (3 / 4 : ℝ) * A ≤ b0) (hb0_hi : b0 ≤ (5 / 4 : ℝ) * A)
    (hb1_lo : (3 / 4 : ℝ) * A ^ 2 ≤ b1) (hb1_hi : b1 ≤ (5 / 4 : ℝ) * A ^ 2) :
    -(3 : ℝ) / A ^ 2 ≤ r0 ^ 2 / r1 - b0 ^ 2 / b1 ∧
      r0 ^ 2 / r1 - b0 ^ 2 / b1 ≤ 4 / A ∧
      r1 ≤ 2 := by
  set θ0 : ℝ := A * r0 - b0
  set θ1 : ℝ := A ^ 2 * r1 - b1
  have hθ0_nn : 0 ≤ θ0 := by linarith
  have hθ0_lt : θ0 < 1 := by linarith
  have hθ1_nn : 0 ≤ θ1 := by linarith
  have hθ1_lt : θ1 < 1 := by linarith
  have hA_pos : 0 < A := by linarith
  have hb0_pos : 0 < b0 := by nlinarith
  have hb1_pos : 0 < b1 := by nlinarith
  have hr1_pos : 0 < r1 := by nlinarith
  have hden_pos : 0 < b1 * (b1 + θ1) := by positivity
  have hdiff : r0 ^ 2 / r1 - b0 ^ 2 / b1 =
      ((2 * θ0 * b0 + θ0 ^ 2) * b1 - b0 ^ 2 * θ1) / (b1 * (b1 + θ1)) := by
    have hAr0 : r0 = (b0 + θ0) / A := by
      field_simp [hA_pos.ne']
      linarith
    have hAr1 : r1 = (b1 + θ1) / A ^ 2 := by
      field_simp [hA_pos.ne']
      linarith
    rw [hAr0, hAr1]
    have hb1t : b1 + θ1 ≠ 0 := by linarith
    field_simp [hA_pos.ne', hb1_pos.ne', hb1t]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hdiff, le_div_iff₀ hden_pos]
    have h1 : 0 ≤ (2 * θ0 * b0 + θ0 ^ 2) * b1 := by positivity
    have h2 : b0 ^ 2 * θ1 ≤ ((5 / 4 : ℝ) * A) ^ 2 * 1 := by nlinarith
    have h3 : (9 / 16 : ℝ) * A ^ 4 ≤ b1 * (b1 + θ1) := by nlinarith
    have h4 : -(3 : ℝ) / A ^ 2 * (b1 * (b1 + θ1)) ≤ -(25 / 16 : ℝ) * A ^ 2 := by
      have hA2 : (0 : ℝ) < A ^ 2 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hA2]
      nlinarith
    linarith
  · rw [hdiff, div_le_iff₀ hden_pos]
    have h1 : 0 ≤ b0 ^ 2 * θ1 := by positivity
    have h2 : 2 * θ0 * b0 + θ0 ^ 2 ≤ 3 * A := by nlinarith
    have h3 : (2 * θ0 * b0 + θ0 ^ 2) * b1 ≤ (3 * A) * b1 := by nlinarith
    have h4 : (3 * A) * b1 ≤ 4 / A * (b1 * (b1 + θ1)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hA_pos]
      nlinarith
    linarith
  · nlinarith

private lemma c70_rat_sum_hankel_cassini_pinhole_dichotomy (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    (hrat : ¬ Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ u v : ℕ → ℕ, ∀ᶠ n in Filter.atTop,
      ρ ^ n < |c69_kappa b n| ∨
        (-(4 : ℝ) * ((2 : ℝ) ^ (2 ^ n))⁻¹ < c69_kappa b n ∧
          c69_kappa b n < -(1 / 4 : ℝ) * ((2 : ℝ) ^ (2 ^ n))⁻¹ ∧
          c5_P b u v n * c5_P b u v (n + 2) = c5_P b u v (n + 1) ^ 2) := by
  obtain ⟨u, v, hu, hv, _hcop, hsum, hlt, hu_step, hv_step, hrig⟩ :=
    c69_rat_sum_ratio_rigidity_bounds b hpos hlim hrat
  refine ⟨u, v, ?_⟩
  let r : ℝ := 1 + (1 - ρ) / 4
  have hr1 : 1 < r := by dsimp [r]; linarith
  have hr0 : 0 < r := by linarith
  have hr2ρ_nn : 0 ≤ r ^ 2 * ρ := by positivity
  have hr2ρ_lt : r ^ 2 * ρ < 1 := by
    have hδ3 : 0 ≤ (1 - ρ) ^ 3 := by
      have : 0 ≤ 1 - ρ := by linarith
      positivity
    dsimp [r]
    nlinarith [sq_nonneg (1 - ρ), hδ3]
  have hP_le : ∀ᶠ n in Filter.atTop, (c5_P b u v n : ℝ) ≤ r ^ n :=
    c22_P_le_r_pow b u v hpos hlim hu hv hsum hlt hu_step hv_step r hr1
  have hP_le_succ : ∀ᶠ n in Filter.atTop, (c5_P b u v (n + 1) : ℝ) ≤ r ^ (n + 1) :=
    (Filter.tendsto_add_atTop_nat 1).eventually hP_le
  have hrig_succ : ∀ᶠ n in Filter.atTop,
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 ^ (n + 1)))⁻¹ ≤
        (b (n + 1) : ℝ) ^ 2 / (b (n + 2) : ℝ) -
          (c5_P b u v (n + 2) : ℝ) / (c5_P b u v (n + 1) : ℝ) ∧
      (b (n + 1) : ℝ) ^ 2 / (b (n + 2) : ℝ) -
          (c5_P b u v (n + 2) : ℝ) / (c5_P b u v (n + 1) : ℝ) ≤
        2 * ((2 : ℝ) ^ (2 ^ (n + 1)))⁻¹ :=
    (Filter.tendsto_add_atTop_nat 1).eventually hrig
  have hpow_le : ∀ᶠ n in Filter.atTop, 2 * ((2 : ℝ) ^ (2 ^ n))⁻¹ ≤ ρ ^ n :=
    c69_two_mul_inv_two_pow_two_pow_le_pow hρ0
  have hsmall : ∀ᶠ n : ℕ in Filter.atTop, (2 * r) * (r ^ 2 * ρ) ^ n < 1 := by
    have ht : Filter.Tendsto (fun n : ℕ => (2 * r) * (r ^ 2 * ρ) ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr2ρ_nn hr2ρ_lt).const_mul (2 * r)
    exact ht.eventually (gt_mem_nhds zero_lt_one)
  have hge4 : ∀ᶠ n : ℕ in Filter.atTop, 4 ≤ n := Filter.eventually_ge_atTop 4
  filter_upwards [hrig, hrig_succ, hP_le, hP_le_succ, hpow_le, hsmall, hge4] with
      n ⟨hs0_lo, hs0_hi⟩ ⟨hs1_lo, hs1_hi⟩ hPn hPn1 h2inv hsm hn4
  by_cases hbig : ρ ^ n < |c69_kappa b n|
  · exact Or.inl hbig
  · right
    push Not at hbig
    have hPn_pos : (0 : ℝ) < (c5_P b u v n : ℝ) :=
      Nat.cast_pos.mpr (c5_P_pos b u v hpos hu hv n)
    have hPn1_pos : (0 : ℝ) < (c5_P b u v (n + 1) : ℝ) :=
      Nat.cast_pos.mpr (c5_P_pos b u v hpos hu hv (n + 1))
    set s0 : ℝ := (b n : ℝ) ^ 2 / (b (n + 1) : ℝ) - (c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ)
    set s1 : ℝ := (b (n + 1) : ℝ) ^ 2 / (b (n + 2) : ℝ) -
        (c5_P b u v (n + 2) : ℝ) / (c5_P b u v (n + 1) : ℝ)
    have hinv_pos : (0 : ℝ) < ((2 : ℝ) ^ (2 ^ n))⁻¹ := by positivity
    have h2n_ge : (16 : ℝ) ≤ (2 : ℝ) ^ (2 ^ n) := by
      have h1 : 16 ≤ 2 ^ n := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn4
      have h2 : (2 : ℝ) ^ 16 ≤ (2 : ℝ) ^ (2 ^ n) :=
        pow_le_pow_right₀ (by norm_num) h1
      linarith [show (16 : ℝ) ≤ (2 : ℝ) ^ 16 by norm_num]
    have hinv_sq : ((2 : ℝ) ^ (2 ^ (n + 1)))⁻¹ = ((2 : ℝ) ^ (2 ^ n))⁻¹ * ((2 : ℝ) ^ (2 ^ n))⁻¹ := by
      have hexp : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
      rw [hexp, pow_add, mul_inv]
    have hinv_le : ((2 : ℝ) ^ (2 ^ n))⁻¹ ≤ (1 / 16 : ℝ) := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    have hs1_le_eighth : s1 ≤ (1 / 8 : ℝ) * ((2 : ℝ) ^ (2 ^ n))⁻¹ := by
      have htmp : 2 * ((2 : ℝ) ^ (2 ^ (n + 1)))⁻¹ ≤ (1 / 8 : ℝ) * ((2 : ℝ) ^ (2 ^ n))⁻¹ := by
        rw [hinv_sq]
        nlinarith
      linarith
    have hs1_nn : 0 ≤ s1 := by
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 ^ (n + 1)))⁻¹ := by positivity
      linarith
    have hds_lo : (3 / 8 : ℝ) * ((2 : ℝ) ^ (2 ^ n))⁻¹ ≤ s0 - s1 := by linarith
    have hds_hi : s0 - s1 ≤ 2 * ((2 : ℝ) ^ (2 ^ n))⁻¹ := by linarith
    have hds_pos : 0 < s0 - s1 := by linarith
    have hcancel : c69_kappa b n + (s0 - s1) =
        (c5_P b u v (n + 2) : ℝ) / (c5_P b u v (n + 1) : ℝ) -
          (c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ) := by
      dsimp only [c69_kappa, s0, s1]
      ring
    set z : ℤ := ((c5_P b u v n * c5_P b u v (n + 2) : ℕ) : ℤ) -
        ((c5_P b u v (n + 1) ^ 2 : ℕ) : ℤ)
    have hz_eq : (z : ℝ) = ((c5_P b u v n : ℝ) * (c5_P b u v (n + 1) : ℝ)) *
        (c69_kappa b n + (s0 - s1)) := by
      rw [hcancel]
      dsimp [z]
      push_cast
      field_simp [hPn_pos.ne', hPn1_pos.ne']
    have hz_abs_lt : |(z : ℝ)| < 1 := by
      rw [hz_eq, abs_mul, abs_of_pos (mul_pos hPn_pos hPn1_pos)]
      have hsum_abs : |c69_kappa b n + (s0 - s1)| ≤ 2 * ρ ^ n := by
        calc |c69_kappa b n + (s0 - s1)|
            ≤ |c69_kappa b n| + |s0 - s1| := abs_add_le _ _
          _ = |c69_kappa b n| + (s0 - s1) := by rw [abs_of_pos hds_pos]
          _ ≤ ρ ^ n + ρ ^ n := by linarith
          _ = 2 * ρ ^ n := by ring
      have hprod_le : (c5_P b u v n : ℝ) * (c5_P b u v (n + 1) : ℝ) * (2 * ρ ^ n) ≤
          (2 * r) * (r ^ 2 * ρ) ^ n := by
        have hPprod : (c5_P b u v n : ℝ) * (c5_P b u v (n + 1) : ℝ) ≤ r ^ n * r ^ (n + 1) :=
          mul_le_mul hPn hPn1 (by positivity) (by positivity)
        have hpow_eq : r ^ n * r ^ (n + 1) * (2 * ρ ^ n) = (2 * r) * (r ^ 2 * ρ) ^ n := by
          rw [pow_succ, mul_pow, ← pow_mul, mul_comm 2 n, pow_mul]
          ring
        nlinarith [pow_nonneg hρ0.le n]
      have hstep : (c5_P b u v n : ℝ) * (c5_P b u v (n + 1) : ℝ) *
          |c69_kappa b n + (s0 - s1)| ≤
          (c5_P b u v n : ℝ) * (c5_P b u v (n + 1) : ℝ) * (2 * ρ ^ n) :=
        mul_le_mul_of_nonneg_left hsum_abs (by positivity)
      linarith
    have hz_lt1 : -(1 : ℝ) < (z : ℝ) ∧ (z : ℝ) < 1 := abs_lt.mp hz_abs_lt
    have hz_lo : (-1 : ℤ) < z := by exact_mod_cast hz_lt1.1
    have hz_hi : z < (1 : ℤ) := by exact_mod_cast hz_lt1.2
    have hz0 : z = 0 := by omega
    have hcassini : c5_P b u v n * c5_P b u v (n + 2) = c5_P b u v (n + 1) ^ 2 := by
      exact_mod_cast sub_eq_zero.mp hz0
    have hkap_eq : c69_kappa b n = -(s0 - s1) := by
      have hzR : (z : ℝ) = 0 := by exact_mod_cast hz0
      rw [hz_eq] at hzR
      have hden_ne : (c5_P b u v n : ℝ) * (c5_P b u v (n + 1) : ℝ) ≠ 0 :=
        (mul_pos hPn_pos hPn1_pos).ne'
      have hzero : c69_kappa b n + (s0 - s1) = 0 := (mul_eq_zero.mp hzR).resolve_left hden_ne
      linarith
    refine ⟨by linarith, by linarith, hcassini⟩

private lemma c70_irrational_of_mult_curvature_forbidden_band_io (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hio : ∃ᶠ n in Filter.atTop,
      (-(ρ ^ n) ≤ c69_kappa b n ∧ c69_kappa b n ≤ -(4 : ℝ) * ((2 : ℝ) ^ (2 ^ n))⁻¹) ∨
      (-(1 / 4 : ℝ) * ((2 : ℝ) ^ (2 ^ n))⁻¹ ≤ c69_kappa b n ∧ c69_kappa b n ≤ ρ ^ n)) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  by_contra hrat
  obtain ⟨_u, _v, hdich⟩ :=
    c70_rat_sum_hankel_cassini_pinhole_dichotomy b hpos hlim hrat hρ0 hρ1
  have h2inv : ∀ᶠ n in Filter.atTop, 2 * ((2 : ℝ) ^ (2 ^ n))⁻¹ ≤ ρ ^ n :=
    c69_two_mul_inv_two_pow_two_pow_le_pow hρ0
  have hev : ∀ᶠ n in Filter.atTop,
      (ρ ^ n < |c69_kappa b n| ∨
        (-(4 : ℝ) * ((2 : ℝ) ^ (2 ^ n))⁻¹ < c69_kappa b n ∧
          c69_kappa b n < -(1 / 4 : ℝ) * ((2 : ℝ) ^ (2 ^ n))⁻¹ ∧
          c5_P b _u _v n * c5_P b _u _v (n + 2) = c5_P b _u _v (n + 1) ^ 2)) ∧
      2 * ((2 : ℝ) ^ (2 ^ n))⁻¹ ≤ ρ ^ n := by
    filter_upwards [hdich, h2inv] with n h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨n, hband, hd, hinv_le⟩ := (hio.and_eventually hev).exists
  have hinv_pos : (0 : ℝ) < ((2 : ℝ) ^ (2 ^ n))⁻¹ := by positivity
  rcases hband with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have habs : |c69_kappa b n| ≤ ρ ^ n := abs_le.mpr ⟨h1, by linarith⟩
    rcases hd with hbig | ⟨hlo, _hhi, _hc⟩
    · linarith
    · linarith
  · have habs : |c69_kappa b n| ≤ ρ ^ n := abs_le.mpr ⟨by linarith, h2⟩
    rcases hd with hbig | ⟨_hlo, hhi, _hc⟩
    · linarith
    · linarith

private lemma c71_toy_geom_prog_den_pow_dvd (P : ℕ → ℕ) (L : ℕ)
    (hpos : ∀ j ≤ L, 0 < P j)
    (hgp : ∀ j, j + 2 ≤ L → P j * P (j + 2) = P (j + 1) ^ 2) :
    let q := P 0 / Nat.gcd (P 0) (P 1)
    0 < q ∧ q ^ L ∣ P 0 ∧ q ^ L ≤ P 0 := by
  intro q
  by_cases hL0 : L = 0
  · subst hL0
    have hP0 : 0 < P 0 := hpos 0 le_rfl
    have hq_pos : 0 < q := by
      dsimp only [q]
      exact Nat.div_pos (Nat.gcd_le_left (P 1) hP0) (Nat.gcd_pos_of_pos_left (P 1) hP0)
    exact ⟨hq_pos, by simp, by simp; omega⟩
  · have hP0 : 0 < P 0 := hpos 0 (Nat.zero_le L)
    have hP1 : 0 < P 1 := hpos 1 (Nat.one_le_iff_ne_zero.mpr hL0)
    have hg_pos : 0 < Nat.gcd (P 0) (P 1) := Nat.gcd_pos_of_pos_left (P 1) hP0
    set g := Nat.gcd (P 0) (P 1)
    set p := P 1 / g
    have hq_pos : 0 < q := Nat.div_pos (Nat.gcd_le_left (P 1) hP0) hg_pos
    have hp_pos : 0 < p := Nat.div_pos (Nat.gcd_le_right (P 0) hP1) hg_pos
    have h0 : g * q = P 0 := Nat.mul_div_cancel' (Nat.gcd_dvd_left (P 0) (P 1))
    have h1 : g * p = P 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right (P 0) (P 1))
    have hcop : Nat.Coprime q p := Nat.coprime_div_gcd_div_gcd hg_pos
    have hrel : ∀ k ≤ L, P k * q ^ k = P 0 * p ^ k := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        match k with
        | 0 => simp
        | 1 =>
          simp only [pow_one]
          calc P 1 * q = g * p * q := by rw [h1]
            _ = g * q * p := by ring
            _ = P 0 * p := by rw [h0]
        | m + 2 =>
          have hm0 : P m * q ^ m = P 0 * p ^ m := ih m (by omega) (by omega)
          have hm1 : P (m + 1) * q ^ (m + 1) = P 0 * p ^ (m + 1) := ih (m + 1) (by omega) (by omega)
          have hgp_m : P m * P (m + 2) = P (m + 1) ^ 2 := hgp m hk
          have hmul : (P 0 * p ^ m) * (P (m + 2) * q ^ (m + 2)) =
              (P 0 * p ^ m) * (P 0 * p ^ (m + 2)) := by
            calc (P 0 * p ^ m) * (P (m + 2) * q ^ (m + 2))
                = (P m * q ^ m) * (P (m + 2) * q ^ (m + 2)) := by rw [hm0]
              _ = (P m * P (m + 2)) * q ^ (2 * m + 2) := by ring
              _ = P (m + 1) ^ 2 * q ^ (2 * m + 2) := by rw [hgp_m]
              _ = (P (m + 1) * q ^ (m + 1)) ^ 2 := by ring
              _ = (P 0 * p ^ (m + 1)) ^ 2 := by rw [hm1]
              _ = (P 0 * p ^ m) * (P 0 * p ^ (m + 2)) := by ring
          exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hP0 (Nat.pow_pos hp_pos)) hmul
    have hdvd_mul : q ^ L ∣ P 0 * p ^ L := ⟨P L, by rw [← hrel L le_rfl, mul_comm]⟩
    have hdvd : q ^ L ∣ P 0 := (hcop.pow L L).dvd_of_dvd_mul_right hdvd_mul
    exact ⟨hq_pos, hdvd, Nat.le_of_dvd hP0 hdvd⟩

private lemma c72_den_lower_bound_of_ratio_window {p q : ℕ} {x : ℝ}
    (hq : 0 < q) (hx : 0 < x)
    (hlo : 1 + x / 2 ≤ (p : ℝ) / (q : ℝ)) (hhi : (p : ℝ) / (q : ℝ) ≤ 1 + 2 * x) :
    1 / (2 * x) ≤ (q : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hlt1 : (1 : ℝ) < (p : ℝ) / (q : ℝ) := by linarith
  have hqp : (q : ℝ) < (p : ℝ) := (one_lt_div hqR).mp hlt1
  have hqp_nat : q < p := by exact_mod_cast hqp
  have hdiff : (1 : ℝ) ≤ (p : ℝ) - (q : ℝ) := by
    have hle : q + 1 ≤ p := by omega
    have hleR : ((q + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hle
    push_cast at hleR
    linarith
  have hhi_mul : (p : ℝ) ≤ (1 + 2 * x) * (q : ℝ) := (div_le_iff₀ hqR).mp hhi
  have h1 : (1 : ℝ) ≤ (q : ℝ) * (2 * x) := by nlinarith
  have h2x : (0 : ℝ) < 2 * x := by linarith
  exact (div_le_iff₀ h2x).mpr h1

private lemma c72_tendsto_add_two_mul_pow_zero {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 2) * ρ ^ n) Filter.atTop (nhds 0) := by
  set δ : ℝ := ρ⁻¹ - 1
  have hδ : 0 < δ := by
    have : (1 : ℝ) < ρ⁻¹ := (one_lt_inv₀ hρ0).mpr hρ1
    linarith
  have hquad : ∀ n : ℕ, ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2 ≤ (1 + δ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hlin : 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n :=
        one_add_mul_le_pow (by linarith) n
      have hstep : (1 + δ) ^ (n + 1) = (1 + δ) ^ n + (1 + δ) ^ n * δ := by ring
      rw [hstep]
      have hmul : (n : ℝ) * δ ^ 2 ≤ (1 + δ) ^ n * δ := by nlinarith
      push_cast
      nlinarith
  have h1d : 1 + δ = ρ⁻¹ := by simp [δ]
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      ((n : ℝ) + 2) * ρ ^ n ≤ (8 / δ ^ 2) * ((n : ℝ)⁻¹) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hq := hquad n
    rw [h1d, inv_pow] at hq
    have hρn_pos : 0 < ρ ^ n := pow_pos hρ0 n
    have hq' : ((n : ℝ) * ((n : ℝ) - 1) / 2) * δ ^ 2 * ρ ^ n ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hq hρn_pos.le
      rwa [inv_mul_cancel₀ hρn_pos.ne'] at this
    have hnum : (n : ℝ) + 2 ≤ 4 * ((n : ℝ) - 1) := by linarith
    have hpos_d : 0 < δ ^ 2 := sq_pos_of_pos hδ
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hmul1 : ((n : ℝ) + 2) * ρ ^ n * ((n : ℝ) * δ ^ 2) ≤ 8 := by nlinarith
    have hnd : 0 < (n : ℝ) * δ ^ 2 := mul_pos hn_pos hpos_d
    have hdiv : ((n : ℝ) + 2) * ρ ^ n ≤ 8 / ((n : ℝ) * δ ^ 2) :=
      (le_div_iff₀ hnd).mpr hmul1
    have heq : 8 / ((n : ℝ) * δ ^ 2) = (8 / δ ^ 2) * (n : ℝ)⁻¹ := by
      field_simp [hn_pos.ne', hpos_d.ne']
    linarith
  have hlim_hi : Filter.Tendsto (fun n : ℕ => (8 / δ ^ 2) * (n : ℝ)⁻¹) Filter.atTop (nhds 0) := by
    have h0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (8 / δ ^ 2)
    simpa [mul_zero] using h0
  exact squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity) hbound hlim_hi

private lemma c72_log2_plateau :
    Filter.Tendsto (fun n : ℕ => Nat.log 2 (n + 2) + 1) Filter.atTop Filter.atTop ∧
    ∀ N : ℕ, ∃ n0 ≥ N, ∃ L ≥ 1,
      (∀ j ≤ L, Nat.log 2 (n0 + j + 2) + 1 = Nat.log 2 (n0 + 2) + 1) ∧
      (∑ k ∈ Finset.range n0, (1 : ℝ) / ((Nat.log 2 (k + 2) + 1 : ℕ) : ℝ)) ≤ 1 * (L : ℝ) := by
  constructor
  · rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨2 ^ M, fun n hn => ?_⟩
    have hlog : M ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  · intro N
    have hpow : N + 2 ≤ 2 ^ (N + 1) := by
      induction N with
      | zero => norm_num
      | succ k ih =>
        rw [pow_succ]
        omega
    refine ⟨2 ^ (N + 1) - 2, by omega, 2 ^ (N + 1) - 1, by omega, ?_, ?_⟩
    · intro j hj
      have h1 : 2 ^ (N + 1) ≤ 2 ^ (N + 1) - 2 + j + 2 := by omega
      have h2 : 2 ^ (N + 1) - 2 + j + 2 < 2 ^ (N + 1 + 1) := by
        rw [pow_succ]
        omega
      have hlogj : Nat.log 2 (2 ^ (N + 1) - 2 + j + 2) = N + 1 :=
        (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).mpr ⟨h1, h2⟩
      have hlog0 : Nat.log 2 (2 ^ (N + 1) - 2 + 2) = N + 1 := by
        have h10 : 2 ^ (N + 1) ≤ 2 ^ (N + 1) - 2 + 2 := by omega
        have h20 : 2 ^ (N + 1) - 2 + 2 < 2 ^ (N + 1 + 1) := by
          rw [pow_succ]
          omega
        exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).mpr ⟨h10, h20⟩
      rw [hlogj, hlog0]
    · calc
        ∑ k ∈ Finset.range (2 ^ (N + 1) - 2), (1 : ℝ) / ((Nat.log 2 (k + 2) + 1 : ℕ) : ℝ)
            ≤ ∑ _k ∈ Finset.range (2 ^ (N + 1) - 2), (1 : ℝ) := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hge : (1 : ℝ) ≤ ((Nat.log 2 (k + 2) + 1 : ℕ) : ℝ) := by
                exact_mod_cast Nat.succ_pos (Nat.log 2 (k + 2))
              exact div_le_one_of_le₀ hge (by positivity)
        _ = ((2 ^ (N + 1) - 2 : ℕ) : ℝ) := by simp
        _ ≤ 1 * ((2 ^ (N + 1) - 1 : ℕ) : ℝ) := by
              rw [one_mul]
              exact_mod_cast (show 2 ^ (N + 1) - 2 ≤ 2 ^ (N + 1) - 1 by omega)

private lemma c72_sqrt_plateau :
    Filter.Tendsto (fun n : ℕ => Nat.sqrt (n + 1)) Filter.atTop Filter.atTop ∧
    ∀ N : ℕ, ∃ n0 ≥ N, ∃ L ≥ 1,
      (∀ j ≤ L, Nat.sqrt (n0 + j + 1) = Nat.sqrt (n0 + 1)) ∧
      (∑ k ∈ Finset.range n0, (1 : ℝ) / ((Nat.sqrt (k + 1) : ℕ) : ℝ)) ≤ (3 / 2 : ℝ) * (L : ℝ) := by
  have hsqrt_block : ∀ t m : ℕ, 1 ≤ t → m ≤ 2 * t → Nat.sqrt (t ^ 2 - 1 + m + 1) = t := by
    intro t m ht hm
    have ht1 : 1 ≤ t ^ 2 := Nat.one_le_pow 2 t ht
    have hge : t * t ≤ t ^ 2 - 1 + m + 1 := by
      have hsq : t ^ 2 = t * t := sq t
      omega
    have hlt : t ^ 2 - 1 + m + 1 < (t + 1) ^ 2 := by
      have hsq : (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 := by ring
      omega
    exact le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr hlt)) (Nat.le_sqrt.mpr hge)
  have hsum_le : ∀ t : ℕ,
      (∑ k ∈ Finset.range (t ^ 2 - 1), (1 : ℝ) / ((Nat.sqrt (k + 1) : ℕ) : ℝ)) ≤ 3 * (t : ℝ) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rcases eq_or_ne t 0 with rfl | ht0
      · simp
      · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
        have htsq : 1 ≤ t ^ 2 := Nat.one_le_pow 2 t ht1
        have hsplit : (t + 1) ^ 2 - 1 = (t ^ 2 - 1) + (2 * t + 1) := by
          have hsq : (t + 1) ^ 2 = t ^ 2 + 2 * t + 1 := by ring
          omega
        rw [hsplit, Finset.sum_range_add]
        have hblock :
            ∑ j ∈ Finset.range (2 * t + 1),
              (1 : ℝ) / ((Nat.sqrt (t ^ 2 - 1 + j + 1) : ℕ) : ℝ) ≤ 3 := by
          calc
            ∑ j ∈ Finset.range (2 * t + 1),
                (1 : ℝ) / ((Nat.sqrt (t ^ 2 - 1 + j + 1) : ℕ) : ℝ)
                = ∑ _j ∈ Finset.range (2 * t + 1), (1 : ℝ) / (t : ℝ) := by
                  refine Finset.sum_congr rfl fun j hj => ?_
                  rw [Finset.mem_range] at hj
                  rw [hsqrt_block t j ht1 (by omega)]
            _ = ((2 * t + 1 : ℕ) : ℝ) / (t : ℝ) := by
                  simp [div_eq_mul_inv]
            _ ≤ 3 := by
                  have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
                  rw [div_le_iff₀ (by linarith)]
                  push_cast
                  linarith
        push_cast
        linarith
  constructor
  · rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨M * M, fun n hn => ?_⟩
    exact Nat.le_sqrt.mpr (by omega)
  · intro N
    set t : ℕ := N + 1
    have ht1 : 1 ≤ t := by omega
    have htsq : N ≤ t ^ 2 - 1 := by
      have hsq : t ^ 2 = N * N + 2 * N + 1 := by simp [t]; ring
      omega
    refine ⟨t ^ 2 - 1, htsq, 2 * t, by omega, ?_, ?_⟩
    · intro j hj
      rw [hsqrt_block t j ht1 hj, hsqrt_block t 0 ht1 (by omega)]
    · have h := hsum_le t
      push_cast
      linarith

private lemma c72_P_le_const_mul_exp_sum (b u v m : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = v n * b n / Nat.gcd (u n * b n - v n) (v n * b n))
    (hm_pos : ∀ n, 0 < m n) (c C ρ : ℝ) (hC : 0 ≤ C) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (happrox : ∀ᶠ n in Filter.atTop,
      |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - (1 + c / (m n : ℝ))| ≤ C * ρ ^ n) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in Filter.atTop,
      (c5_P b u v n : ℝ) ≤ K * Real.exp (max c 0 * ∑ k ∈ Finset.range n, (1 : ℝ) / (m k : ℝ)) := by
  let w : ℕ → ℝ := fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)
  have hw_pos : ∀ n, 0 < w n := fun n => div_pos (Nat.cast_pos.mpr (hpos n)) (by positivity)
  have hrig := c69_P_ratio_rigidity_bounds b u v hpos hlim hu hv hsum hlt hu_step hv_step
  have hw_half : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) ≤ w n :=
    hlim.eventually (Ici_mem_nhds (by norm_num))
  have hev : ∀ᶠ n in Filter.atTop,
      ((1 / 2 : ℝ) * ((2 : ℝ) ^ (2 ^ n))⁻¹ ≤
        (b n : ℝ) ^ 2 / (b (n + 1) : ℝ) - (c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ)) ∧
      |w n - (1 + c / (m n : ℝ))| ≤ C * ρ ^ n ∧ (1 / 2 : ℝ) ≤ w n := by
    filter_upwards [hrig, happrox, hw_half] with n h1 h2 h3
    exact ⟨h1.1, h2, h3⟩
  rcases Filter.eventually_atTop.mp hev with ⟨N0, hN0⟩
  have hstep : ∀ n ≥ N0, (c5_P b u v (n + 1) : ℝ) * w (n + 1) ≤ (c5_P b u v n : ℝ) * w n * w n := by
    intro n hn
    have hPpos : (0 : ℝ) < (c5_P b u v n : ℝ) := Nat.cast_pos.mpr (c5_P_pos b u v hpos hu hv n)
    have hratio : (c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ) ≤ (b n : ℝ) ^ 2 / (b (n + 1) : ℝ) := by
      have h1 := (hN0 n hn).1
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 ^ n))⁻¹ := by positivity
      linarith
    have hpow2 : (2 : ℝ) ^ (2 ^ (n + 1)) = ((2 : ℝ) ^ (2 ^ n)) ^ 2 := by
      rw [pow_succ, pow_mul]
    have hratio_w : (b n : ℝ) ^ 2 / (b (n + 1) : ℝ) = w n ^ 2 / w (n + 1) := by
      simp only [w]
      have h2pos : (2 : ℝ) ^ (2 ^ n) ≠ 0 := by positivity
      have hb1 : (b (n + 1) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hpos (n + 1))).ne'
      rw [hpow2]
      field_simp [h2pos, hb1]
    rw [hratio_w] at hratio
    have hmul := mul_le_mul_of_nonneg_right hratio (mul_pos hPpos (hw_pos (n + 1))).le
    have hPne : (c5_P b u v n : ℝ) ≠ 0 := hPpos.ne'
    have hwne : w (n + 1) ≠ 0 := (hw_pos (n + 1)).ne'
    have hlhs : (c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ) * ((c5_P b u v n : ℝ) * w (n + 1)) =
        (c5_P b u v (n + 1) : ℝ) * w (n + 1) := by field_simp [hPne]
    have hrhs : w n ^ 2 / w (n + 1) * ((c5_P b u v n : ℝ) * w (n + 1)) =
        (c5_P b u v n : ℝ) * w n * w n := by field_simp [hwne]
    linarith
  have hprod_ind : ∀ d : ℕ,
      (c5_P b u v (N0 + d) : ℝ) * w (N0 + d) ≤
        ((c5_P b u v N0 : ℝ) * w N0) * ∏ j ∈ Finset.range d, w (N0 + j) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.prod_range_succ, ← mul_assoc]
      have hst := hstep (N0 + d) (by omega)
      have h1 : N0 + (d + 1) = N0 + d + 1 := by omega
      rw [h1]
      exact le_trans hst (mul_le_mul_of_nonneg_right ih (hw_pos (N0 + d)).le)
  have hgeom : ∀ n : ℕ, (∑ k ∈ Finset.range n, ρ ^ k) ≤ 1 / (1 - ρ) := by
    intro n
    have h1m : 0 < 1 - ρ := by linarith
    rw [le_div_iff₀ h1m]
    have hgs : (∑ k ∈ Finset.range n, ρ ^ k) * (1 - ρ) = 1 - ρ ^ n := by
      have := geom_sum_mul ρ n
      linarith
    have hnn : 0 ≤ ρ ^ n := pow_nonneg hρ0.le n
    linarith
  refine ⟨2 * ((c5_P b u v N0 : ℝ) * w N0) * Real.exp (C / (1 - ρ)), ?_, ?_⟩
  · have hP0 : (0 : ℝ) < (c5_P b u v N0 : ℝ) := Nat.cast_pos.mpr (c5_P_pos b u v hpos hu hv N0)
    have hW0 : 0 < w N0 := hw_pos N0
    positivity
  · filter_upwards [Filter.eventually_ge_atTop N0] with n hn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hpw := hprod_ind d
    have hw_lo : (1 / 2 : ℝ) ≤ w (N0 + d) := (hN0 (N0 + d) (by omega)).2.2
    have hP_le : (c5_P b u v (N0 + d) : ℝ) ≤ 2 * ((c5_P b u v (N0 + d) : ℝ) * w (N0 + d)) := by
      have hPnn : (0 : ℝ) ≤ (c5_P b u v (N0 + d) : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hprod_exp :
        ∏ j ∈ Finset.range d, w (N0 + j) ≤
          Real.exp (max c 0 * ∑ k ∈ Finset.range (N0 + d), (1 : ℝ) / (m k : ℝ) + C / (1 - ρ)) := by
      have hterm : ∀ j ∈ Finset.range d,
          w (N0 + j) ≤ Real.exp (max c 0 / (m (N0 + j) : ℝ) + C * ρ ^ (N0 + j)) := by
        intro j _
        have habs := (hN0 (N0 + j) (by omega)).2.1
        have hle1 : w (N0 + j) ≤ 1 + c / (m (N0 + j) : ℝ) + C * ρ ^ (N0 + j) := by
          linarith [(abs_le.mp habs).2]
        have hmpos : (0 : ℝ) < (m (N0 + j) : ℝ) := Nat.cast_pos.mpr (hm_pos (N0 + j))
        have hcm : c / (m (N0 + j) : ℝ) ≤ max c 0 / (m (N0 + j) : ℝ) :=
          div_le_div_of_nonneg_right (le_max_left c 0) hmpos.le
        have hexp := Real.add_one_le_exp (max c 0 / (m (N0 + j) : ℝ) + C * ρ ^ (N0 + j))
        linarith
      calc
        ∏ j ∈ Finset.range d, w (N0 + j)
            ≤ ∏ j ∈ Finset.range d, Real.exp (max c 0 / (m (N0 + j) : ℝ) + C * ρ ^ (N0 + j)) := by
              gcongr with j hj
              exact hterm j hj
        _ = Real.exp (∑ j ∈ Finset.range d, (max c 0 / (m (N0 + j) : ℝ) + C * ρ ^ (N0 + j))) := by
              rw [Real.exp_sum]
        _ ≤ Real.exp (max c 0 * ∑ k ∈ Finset.range (N0 + d), (1 : ℝ) / (m k : ℝ) + C / (1 - ρ)) := by
              apply Real.exp_le_exp.mpr
              rw [Finset.sum_add_distrib]
              have hs1 : ∑ j ∈ Finset.range d, max c 0 / (m (N0 + j) : ℝ) ≤
                  max c 0 * ∑ k ∈ Finset.range (N0 + d), (1 : ℝ) / (m k : ℝ) := by
                have heq : ∑ j ∈ Finset.range d, max c 0 / (m (N0 + j) : ℝ) =
                    max c 0 * ∑ j ∈ Finset.range d, (1 : ℝ) / (m (N0 + j) : ℝ) := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ => by ring
                rw [heq]
                refine mul_le_mul_of_nonneg_left ?_ (le_max_right c 0)
                rw [Finset.sum_range_add]
                have hnn : 0 ≤ ∑ k ∈ Finset.range N0, (1 : ℝ) / (m k : ℝ) :=
                  Finset.sum_nonneg fun k _ => by positivity
                linarith
              have hs2 : ∑ j ∈ Finset.range d, C * ρ ^ (N0 + j) ≤ C / (1 - ρ) := by
                rw [← Finset.mul_sum]
                have hsub : ∑ j ∈ Finset.range d, ρ ^ (N0 + j) ≤ ∑ k ∈ Finset.range (N0 + d), ρ ^ k := by
                  rw [Finset.sum_range_add]
                  have hnn : 0 ≤ ∑ k ∈ Finset.range N0, ρ ^ k :=
                    Finset.sum_nonneg fun k _ => pow_nonneg hρ0.le k
                  linarith
                calc
                  C * ∑ j ∈ Finset.range d, ρ ^ (N0 + j)
                      ≤ C * ∑ k ∈ Finset.range (N0 + d), ρ ^ k := mul_le_mul_of_nonneg_left hsub hC
                  _ ≤ C * (1 / (1 - ρ)) := mul_le_mul_of_nonneg_left (hgeom (N0 + d)) hC
                  _ = C / (1 - ρ) := by ring
              linarith
    have hP0w0 : 0 ≤ (c5_P b u v N0 : ℝ) * w N0 :=
      mul_nonneg (Nat.cast_nonneg _) (hw_pos N0).le
    calc
      (c5_P b u v (N0 + d) : ℝ)
          ≤ 2 * ((c5_P b u v (N0 + d) : ℝ) * w (N0 + d)) := hP_le
      _ ≤ 2 * (((c5_P b u v N0 : ℝ) * w N0) * ∏ j ∈ Finset.range d, w (N0 + j)) := by linarith
      _ ≤ 2 * (((c5_P b u v N0 : ℝ) * w N0) *
            Real.exp (max c 0 * ∑ k ∈ Finset.range (N0 + d), (1 : ℝ) / (m k : ℝ) + C / (1 - ρ))) := by
            gcongr
      _ = 2 * ((c5_P b u v N0 : ℝ) * w N0) * Real.exp (C / (1 - ρ)) *
            Real.exp (max c 0 * ∑ k ∈ Finset.range (N0 + d), (1 : ℝ) / (m k : ℝ)) := by
            rw [Real.exp_add]; ring

private lemma c72_P_pinhole_of_uv (b u v : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = v n * b n / Nat.gcd (u n * b n - v n) (v n * b n))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ᶠ n in Filter.atTop,
      |c69_kappa b n| ≤ ρ ^ n →
      c5_P b u v n * c5_P b u v (n + 2) = c5_P b u v (n + 1) ^ 2 := by
  set r : ℝ := 1 + (1 - ρ) / 4
  have hr1 : 1 < r := by simp [r]; linarith
  have hr2ρ_lt : r ^ 2 * ρ < 1 := by
    have h1 : 1 - r ^ 2 * ρ = (1 - ρ) * (1 / 2 + 7 / 16 * (1 - ρ) + 1 / 16 * (1 - ρ) ^ 2) := by
      simp [r]; ring
    have hpos_t : 0 < 1 - ρ := by linarith
    have hpos_f : 0 < 1 / 2 + 7 / 16 * (1 - ρ) + 1 / 16 * (1 - ρ) ^ 2 := by nlinarith
    nlinarith
  have hr2ρ_nn : 0 ≤ r ^ 2 * ρ := by positivity
  have hrig := c69_P_ratio_rigidity_bounds b u v hpos hlim hu hv hsum hlt hu_step hv_step
  have hrig1 := (Filter.tendsto_add_atTop_nat 1).eventually hrig
  have hP_le := c22_P_le_r_pow b u v hpos hlim hu hv hsum hlt hu_step hv_step r hr1
  have hP_le1 := (Filter.tendsto_add_atTop_nat 1).eventually hP_le
  have h2pow := c69_two_mul_inv_two_pow_two_pow_le_pow hρ0
  have hsmall : ∀ᶠ n in Filter.atTop, 2 * r * (r ^ 2 * ρ) ^ n < 1 := by
    have hlim0 : Filter.Tendsto (fun n : ℕ => 2 * r * (r ^ 2 * ρ) ^ n) Filter.atTop (nhds 0) := by
      have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hr2ρ_nn hr2ρ_lt).const_mul (2 * r)
      simpa [mul_zero] using h0
    exact hlim0.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hrig, hrig1, hP_le, hP_le1, h2pow, hsmall] with n h0 h1 hPn hPn1 h2n hsm hκ
  have hP0 : (0 : ℝ) < (c5_P b u v n : ℝ) := Nat.cast_pos.mpr (c5_P_pos b u v hpos hu hv n)
  have hP1 : (0 : ℝ) < (c5_P b u v (n + 1) : ℝ) := Nat.cast_pos.mpr (c5_P_pos b u v hpos hu hv (n + 1))
  have h2mono : ((2 : ℝ) ^ (2 ^ (n + 1)))⁻¹ ≤ ((2 : ℝ) ^ (2 ^ n))⁻¹ := by
    have hpow : (2 : ℝ) ^ (2 ^ n) ≤ (2 : ℝ) ^ (2 ^ (n + 1)) := by
      have hexp : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
      exact pow_le_pow_right₀ (by norm_num) hexp
    exact inv_anti₀ (by positivity) hpow
  have hdiff_abs :
      |(c5_P b u v (n + 2) : ℝ) / (c5_P b u v (n + 1) : ℝ) -
        (c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ)| ≤ 2 * ρ ^ n := by
    have hκ_def : c69_kappa b n =
        (b (n + 1) : ℝ) ^ 2 / (b (n + 2) : ℝ) - (b n : ℝ) ^ 2 / (b (n + 1) : ℝ) := rfl
    have hident :
        (c5_P b u v (n + 2) : ℝ) / (c5_P b u v (n + 1) : ℝ) -
          (c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ) =
        c69_kappa b n +
          ((b n : ℝ) ^ 2 / (b (n + 1) : ℝ) - (c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ)) -
          ((b (n + 1) : ℝ) ^ 2 / (b (n + 2) : ℝ) - (c5_P b u v (n + 2) : ℝ) / (c5_P b u v (n + 1) : ℝ)) := by
      rw [hκ_def]; ring
    rw [hident, abs_le]
    have hκb := abs_le.mp hκ
    have hinv_nn : (0 : ℝ) ≤ ((2 : ℝ) ^ (2 ^ (n + 1)))⁻¹ := by positivity
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2mono, h2n, hκb.1, hκb.2]
  have hmul_abs :
      |(c5_P b u v n : ℝ) * (c5_P b u v (n + 2) : ℝ) - (c5_P b u v (n + 1) : ℝ) ^ 2| < 1 := by
    have hfac :
        (c5_P b u v n : ℝ) * (c5_P b u v (n + 2) : ℝ) - (c5_P b u v (n + 1) : ℝ) ^ 2 =
        ((c5_P b u v n : ℝ) * (c5_P b u v (n + 1) : ℝ)) *
          ((c5_P b u v (n + 2) : ℝ) / (c5_P b u v (n + 1) : ℝ) -
            (c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ)) := by
      field_simp [hP0.ne', hP1.ne']
    rw [hfac, abs_mul, abs_of_pos (mul_pos hP0 hP1)]
    have hPprod : (c5_P b u v n : ℝ) * (c5_P b u v (n + 1) : ℝ) ≤ r ^ n * r ^ (n + 1) :=
      mul_le_mul hPn hPn1 hP1.le (by positivity)
    have hpow_eq : r ^ n * r ^ (n + 1) * (2 * ρ ^ n) = 2 * r * (r ^ 2 * ρ) ^ n := by
      rw [pow_succ, mul_pow, ← pow_mul, mul_comm 2 n, pow_mul]; ring
    calc
      (c5_P b u v n : ℝ) * (c5_P b u v (n + 1) : ℝ) *
          |(c5_P b u v (n + 2) : ℝ) / (c5_P b u v (n + 1) : ℝ) -
            (c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ)|
          ≤ (c5_P b u v n : ℝ) * (c5_P b u v (n + 1) : ℝ) * (2 * ρ ^ n) :=
            mul_le_mul_of_nonneg_left hdiff_abs (mul_pos hP0 hP1).le
      _ ≤ (r ^ n * r ^ (n + 1)) * (2 * ρ ^ n) :=
            mul_le_mul_of_nonneg_right hPprod (by positivity)
      _ = 2 * r * (r ^ 2 * ρ) ^ n := hpow_eq
      _ < 1 := hsm
  have hcast :
      |((((c5_P b u v n * c5_P b u v (n + 2) : ℕ) : ℤ) -
          ((c5_P b u v (n + 1) ^ 2 : ℕ) : ℤ) : ℤ) : ℝ)| < 1 := by
    push_cast
    exact hmul_abs
  have hlt1 : |((c5_P b u v n * c5_P b u v (n + 2) : ℕ) : ℤ) - ((c5_P b u v (n + 1) ^ 2 : ℕ) : ℤ)| < 1 := by
    exact_mod_cast hcast
  have ⟨hl1, hl2⟩ := abs_lt.mp hlt1
  have heqZ : ((c5_P b u v n * c5_P b u v (n + 2) : ℕ) : ℤ) = ((c5_P b u v (n + 1) ^ 2 : ℕ) : ℤ) := by
    omega
  exact_mod_cast heqZ

private lemma c73_ratio_sub_bound_of_approx {r0 r1 u δ : ℝ}
    (hr0_lo : 0 ≤ r0) (hr0_hi : r0 ≤ 2) (hr1_lo : (1 / 2 : ℝ) ≤ r1) (hu_lo : 0 ≤ u) (hu_hi : u ≤ 2)
    (h0 : |r0 - u| ≤ δ) (h1 : |r1 - u| ≤ δ) :
    |r0 ^ 2 / r1 - u| ≤ 12 * δ := by
  have hr1_pos : 0 < r1 := by linarith
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) h0
  have hr0_abs : |r0 + u| ≤ 4 := by
    rw [abs_le]
    constructor <;> linarith
  have hnum : |r0 ^ 2 - u * r1| ≤ 6 * δ := by
    have heq : r0 ^ 2 - u * r1 = (r0 - u) * (r0 + u) - u * (r1 - u) := by ring
    rw [heq]
    calc
      |(r0 - u) * (r0 + u) - u * (r1 - u)|
          ≤ |(r0 - u) * (r0 + u)| + |u * (r1 - u)| := abs_sub _ _
      _ = |r0 - u| * |r0 + u| + |u| * |r1 - u| := by rw [abs_mul, abs_mul]
      _ ≤ δ * 4 + 2 * δ := by
          have hu_abs : |u| ≤ 2 := by rw [abs_of_nonneg hu_lo]; exact hu_hi
          nlinarith [abs_nonneg (r0 - u), abs_nonneg (r1 - u)]
      _ = 6 * δ := by ring
  have heq2 : r0 ^ 2 / r1 - u = (r0 ^ 2 - u * r1) / r1 := by
    field_simp [ne_of_gt hr1_pos]
  rw [heq2, abs_div, abs_of_pos hr1_pos, div_le_iff₀ hr1_pos]
  nlinarith

private lemma c73_toy_not_pow_of_between_consec_pows {a b m A B : ℕ}
    (hb : 2 ≤ b) (hcop : Nat.Coprime a b) (hm : 1 ≤ m) (hA : 0 < A) (_hB : 0 < B) :
    A ^ b * (m ^ b + 1) ^ a ≠ B ^ b := by
  intro h
  set g := A.gcd B
  have hg : 0 < g := Nat.gcd_pos_of_pos_left B hA
  set A' := A / g
  set B' := B / g
  have hAeq : g * A' = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)
  have hBeq : g * B' = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)
  have h1 : A' ^ b * (m ^ b + 1) ^ a = B' ^ b := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hg b)
    calc
      g ^ b * (A' ^ b * (m ^ b + 1) ^ a) = (g * A') ^ b * (m ^ b + 1) ^ a := by ring
      _ = A ^ b * (m ^ b + 1) ^ a := by rw [hAeq]
      _ = B ^ b := h
      _ = (g * B') ^ b := by rw [hBeq]
      _ = g ^ b * B' ^ b := by ring
  have hcop' : Nat.Coprime (A' ^ b) (B' ^ b) := (Nat.coprime_div_gcd_div_gcd hg).pow b b
  have hA'dvd : A' ^ b ∣ B' ^ b := ⟨(m ^ b + 1) ^ a, h1.symm⟩
  have hA'1 : A' ^ b = 1 := Nat.eq_one_of_dvd_one (hcop'.dvd_of_dvd_mul_right (by simpa using hA'dvd))
  have hpow : (m ^ b + 1) ^ a = B' ^ b := by simpa [hA'1] using h1
  set n := m ^ b + 1
  have hn0 : n ≠ 0 := by omega
  have hdvd : ∀ p, b ∣ n.factorization p := by
    intro p
    have hfac : (n ^ a).factorization p = (B' ^ b).factorization p := by rw [hpow]
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
    exact hcop.symm.dvd_of_dvd_mul_left ⟨B'.factorization p, hfac⟩
  set k := ∏ p ∈ n.factorization.support, p ^ (n.factorization p / b)
  have hkb : k ^ b = n := by
    have hfp : k ^ b = ∏ p ∈ n.factorization.support, p ^ n.factorization p := by
      dsimp only [k]
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl ?_
      intro p _
      rw [← pow_mul, Nat.div_mul_cancel (hdvd p)]
    rw [hfp]
    exact Nat.prod_factorization_pow_eq_self hn0
  have hlt1 : m ^ b < k ^ b := by rw [hkb]; omega
  have hkm : m < k := by
    by_contra hle
    exact Nat.not_lt.mpr (Nat.pow_le_pow_left (Nat.not_lt.mp hle) b) hlt1
  have hpow_strict : ∀ t, 2 ≤ t → m ^ t + 1 < (m + 1) ^ t := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht2 : 2 ≤ t
      · have hih := ih ht2
        have hmt : 1 ≤ m ^ t := Nat.one_le_pow t m hm
        rw [pow_succ, pow_succ]
        nlinarith
      · have ht1 : t = 1 := by omega
        subst ht1
        show m ^ 2 + 1 < (m + 1) ^ 2
        nlinarith
  have hstrict := hpow_strict b hb
  have hle2 : (m + 1) ^ b ≤ k ^ b := Nat.pow_le_pow_left hkm b
  omega

private lemma c74_pow_gt_const_mul_exp {x C0 B : ℝ} {L : ℕ}
    (hC0 : 0 ≤ C0) (hL : 1 ≤ L) (hx : (C0 + 1) * Real.exp B ≤ x) :
    C0 * Real.exp (B * (L : ℝ)) < x ^ L := by
  have h1 : 1 ≤ C0 + 1 := by linarith
  have hpow1 : C0 + 1 ≤ (C0 + 1) ^ L := by
    simpa only [pow_one] using pow_le_pow_right₀ h1 hL
  have hpow_le : ((C0 + 1) * Real.exp B) ^ L ≤ x ^ L :=
    pow_le_pow_left₀ (by positivity) hx L
  rw [mul_pow, ← Real.exp_nat_mul, mul_comm (L : ℝ) B] at hpow_le
  have hstrict : C0 * Real.exp (B * (L : ℝ)) < (C0 + 1) * Real.exp (B * (L : ℝ)) := by
    have : 0 < Real.exp (B * (L : ℝ)) := Real.exp_pos _
    nlinarith
  have hmid : (C0 + 1) * Real.exp (B * (L : ℝ)) ≤ (C0 + 1) ^ L * Real.exp (B * (L : ℝ)) :=
    mul_le_mul_of_nonneg_right hpow1 (le_of_lt (Real.exp_pos _))
  linarith

private lemma c74_liouville_int_nonzero_and_bound
    {a b m s P0 P1 : ℕ} {r : ℤ} {y1 : ℝ}
    (hb : 2 ≤ b) (hcop : Nat.Coprime a b) (hm : 1 ≤ m)
    (hs : 0 < s) (hr : r ≠ 0) (hP1 : 0 < P1)
    (hy1_pow : y1 ^ b = ((m ^ b + 1 : ℕ) : ℝ) ^ a) :
    let U : ℤ := ((s : ℤ) * (m ^ a : ℕ) + r) ^ 2
    let V : ℤ := ((s : ℤ) * (m ^ a : ℕ)) ^ 2
    let A : ℤ := (s : ℤ) * (U * (P0 : ℤ) - V * (P1 : ℤ))
    let B : ℤ := r * V * (P1 : ℤ)
    (A ^ b * ((m ^ b + 1 : ℕ) : ℤ) ^ a - B ^ b ≠ 0) ∧
    |(A : ℝ) ^ b * (((m ^ b + 1 : ℕ) : ℝ) ^ a) - (B : ℝ) ^ b| ≤
      (b : ℝ) * (max |(A : ℝ) * y1| |(B : ℝ)|) ^ (b - 1) * |(A : ℝ) * y1 - (B : ℝ)| := by
  intro U V A B
  constructor
  · intro h0
    have heq : A ^ b * ((m ^ b + 1 : ℕ) : ℤ) ^ a = B ^ b := sub_eq_zero.mp h0
    have hnat : A.natAbs ^ b * (m ^ b + 1) ^ a = B.natAbs ^ b := by
      have h1 := congrArg Int.natAbs heq
      simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using h1
    have hVne : V ≠ 0 := by
      dsimp only [V]
      have hs' : (s : ℤ) ≠ 0 := by omega
      have hm' : ((m ^ a : ℕ) : ℤ) ≠ 0 := by
        have : 0 < m ^ a := pow_pos (by omega) a
        omega
      exact pow_ne_zero 2 (mul_ne_zero hs' hm')
    have hBne : B ≠ 0 := by
      dsimp only [B]
      have hP1' : (P1 : ℤ) ≠ 0 := by omega
      exact mul_ne_zero (mul_ne_zero hr hVne) hP1'
    have hBpos : 0 < B.natAbs := Int.natAbs_pos.mpr hBne
    have hApos : 0 < A.natAbs := by
      by_contra hA0
      have hAeq : A.natAbs = 0 := by omega
      rw [hAeq, zero_pow (by omega : b ≠ 0), zero_mul] at hnat
      have : 0 < B.natAbs ^ b := pow_pos hBpos b
      omega
    exact c73_toy_not_pow_of_between_consec_pows hb hcop hm hApos hBpos hnat
  · rw [← hy1_pow, ← mul_pow]
    set x : ℝ := (A : ℝ) * y1
    set z : ℝ := (B : ℝ)
    set M : ℝ := max |x| |z|
    have hfac : x ^ b - z ^ b = (∑ i ∈ Finset.range b, x ^ i * z ^ (b - 1 - i)) * (x - z) :=
      (geom_sum₂_mul x z b).symm
    rw [hfac, abs_mul]
    have hsum : |∑ i ∈ Finset.range b, x ^ i * z ^ (b - 1 - i)| ≤ (b : ℝ) * M ^ (b - 1) := by
      calc |∑ i ∈ Finset.range b, x ^ i * z ^ (b - 1 - i)|
          ≤ ∑ i ∈ Finset.range b, |x ^ i * z ^ (b - 1 - i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range b, M ^ (b - 1) := by
            apply Finset.sum_le_sum
            intro i hi
            have hi' : i < b := Finset.mem_range.mp hi
            rw [abs_mul, abs_pow, abs_pow]
            have hxM : |x| ≤ M := le_max_left _ _
            have hzM : |z| ≤ M := le_max_right _ _
            calc |x| ^ i * |z| ^ (b - 1 - i)
                ≤ M ^ i * M ^ (b - 1 - i) :=
                  mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hxM i)
                    (pow_le_pow_left₀ (abs_nonneg _) hzM _) (by positivity) (by positivity)
              _ = M ^ (i + (b - 1 - i)) := (pow_add M i (b - 1 - i)).symm
              _ = M ^ (b - 1) := by congr 1; omega
        _ = (b : ℝ) * M ^ (b - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)

private lemma c74_tendsto_one_of_approx
    (b m : ℕ → ℕ) (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    {c C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - (1 + c / (m n : ℝ))| ≤ C * ρ ^ n) :
    Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1) := by
  have hm_real : Filter.Tendsto (fun n => (m n : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.comp hm_top
  have hcm : Filter.Tendsto (fun n => |c| / (m n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hm_real
  have hrho : Filter.Tendsto (fun n => C * ρ ^ n) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul C
  have hsum : Filter.Tendsto (fun n => C * ρ ^ n + |c| / (m n : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [add_zero] using hrho.add hcm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hsum
  rw [Real.norm_eq_abs]
  have h1 := happrox n
  have h2 : (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - 1 =
      ((b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - (1 + c / (m n : ℝ))) + c / (m n : ℝ) := by ring
  rw [h2]
  calc |((b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - (1 + c / (m n : ℝ))) + c / (m n : ℝ)|
      ≤ |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - (1 + c / (m n : ℝ))| + |c / (m n : ℝ)| := abs_add_le _ _
    _ ≤ C * ρ ^ n + |c| / (m n : ℝ) := by
        rw [abs_div, Nat.abs_cast]
        linarith

private lemma c74_kappa_abs_le_of_plateau
    (b : ℕ → ℕ) {u δ : ℝ} {k : ℕ}
    (hr0_lo : (1 / 2 : ℝ) ≤ (b k : ℝ) / (2 : ℝ) ^ (2 ^ k))
    (hr0_hi : (b k : ℝ) / (2 : ℝ) ^ (2 ^ k) ≤ 2)
    (hr1_lo : (1 / 2 : ℝ) ≤ (b (k + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (k + 1)))
    (hr1_hi : (b (k + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (k + 1)) ≤ 2)
    (hr2_lo : (1 / 2 : ℝ) ≤ (b (k + 2) : ℝ) / (2 : ℝ) ^ (2 ^ (k + 2)))
    (hu_lo : 0 ≤ u) (hu_hi : u ≤ 2)
    (h0 : |(b k : ℝ) / (2 : ℝ) ^ (2 ^ k) - u| ≤ δ)
    (h1 : |(b (k + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (k + 1)) - u| ≤ δ)
    (h2 : |(b (k + 2) : ℝ) / (2 : ℝ) ^ (2 ^ (k + 2)) - u| ≤ δ) :
    |c69_kappa b k| ≤ 24 * δ := by
  have hpow : ∀ n : ℕ, ((2 : ℝ) ^ (2 ^ n)) ^ 2 = (2 : ℝ) ^ (2 ^ (n + 1)) := by
    intro n
    rw [← pow_mul, pow_succ, mul_comm (2 ^ n) 2]
  have hdiv : ∀ n : ℕ, ((b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) ^ 2 /
      ((b (n + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (n + 1))) = (b n : ℝ) ^ 2 / (b (n + 1) : ℝ) := by
    intro n
    have h2n1 : ((2 : ℝ) ^ (2 ^ (n + 1))) ≠ 0 := by positivity
    rw [div_pow, hpow n, div_div_div_cancel_right₀ h2n1]
  have hkap : c69_kappa b k =
      (((b (k + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (k + 1))) ^ 2 /
        ((b (k + 2) : ℝ) / (2 : ℝ) ^ (2 ^ (k + 2))) - u) -
      (((b k : ℝ) / (2 : ℝ) ^ (2 ^ k)) ^ 2 /
        ((b (k + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (k + 1))) - u) := by
    unfold c69_kappa
    rw [hdiv (k + 1), hdiv k]
    ring
  have hb0 := c73_ratio_sub_bound_of_approx (by linarith) hr0_hi hr1_lo hu_lo hu_hi h0 h1
  have hb1 := c73_ratio_sub_bound_of_approx (by linarith) hr1_hi hr2_lo hu_lo hu_hi h1 h2
  rw [hkap]
  calc |(((b (k + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (k + 1))) ^ 2 /
          ((b (k + 2) : ℝ) / (2 : ℝ) ^ (2 ^ (k + 2))) - u) -
        (((b k : ℝ) / (2 : ℝ) ^ (2 ^ k)) ^ 2 /
          ((b (k + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (k + 1))) - u)|
      ≤ |((b (k + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (k + 1))) ^ 2 /
          ((b (k + 2) : ℝ) / (2 : ℝ) ^ (2 ^ (k + 2))) - u| +
        |((b k : ℝ) / (2 : ℝ) ^ (2 ^ k)) ^ 2 /
          ((b (k + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (k + 1))) - u| := abs_sub _ _
    _ ≤ 12 * δ + 12 * δ := add_le_add hb1 hb0
    _ = 24 * δ := by ring

private lemma c74_summable_inv_of_tendsto_one
    (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1)) :
    Summable (fun n : ℕ => (1 : ℝ) / (b n : ℝ)) := by
  have hge : ∀ᶠ n : ℕ in Filter.atTop, (1 / 2 : ℝ) ≤ (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) :=
    hlim.eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hdom : Summable (fun n : ℕ => (2 : ℝ) * ((1 / 2 : ℝ) ^ n)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
  refine Summable.of_norm_bounded_eventually_nat hdom ?_
  filter_upwards [hge] with n hn
  have hbpos : (0 : ℝ) < (b n : ℝ) := Nat.cast_pos.mpr (hpos n)
  rw [Real.norm_of_nonneg (by positivity)]
  have h2n : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 ^ n) :=
    pow_le_pow_right₀ (by norm_num) (Nat.lt_two_pow_self.le)
  have hbn : (2 : ℝ) ^ (2 ^ n) / 2 ≤ (b n : ℝ) := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
    rw [le_div_iff₀ h2pos] at hn
    linarith
  have hbn2 : (2 : ℝ) ^ n / 2 ≤ (b n : ℝ) := by linarith
  have h2npos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [one_div, inv_le_iff_one_le_mul₀' hbpos]
  calc (1 : ℝ) = ((2 : ℝ) ^ n / 2) * (2 * ((1 / 2 : ℝ) ^ n)) := by
        rw [one_div, inv_pow]
        field_simp
    _ ≤ (b n : ℝ) * (2 * ((1 / 2 : ℝ) ^ n)) :=
        mul_le_mul_of_nonneg_right hbn2 (by positivity)

private lemma c75_plateau_q_lower_bound {P0 P1 m : ℕ} {c : ℝ}
    (hP0 : 0 < P0) (hm : 0 < m) (hc : 0 < c)
    (hwin : |(P1 : ℝ) / (P0 : ℝ) - (1 + c / (m : ℝ))| ≤ c / (2 * (m : ℝ))) :
    (m : ℝ) / (2 * c) ≤ ((P0 / Nat.gcd P0 P1 : ℕ) : ℝ) := by
  set g : ℕ := Nat.gcd P0 P1
  set p : ℕ := P1 / g
  set q : ℕ := P0 / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left P1 hP0
  have hq_mul : q * g = P0 := Nat.div_mul_cancel (Nat.gcd_dvd_left P0 P1)
  have hp_mul : p * g = P1 := Nat.div_mul_cancel (Nat.gcd_dvd_right P0 P1)
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hP0 (Nat.gcd_dvd_left P0 P1)) hg_pos
  have hratio : (p : ℝ) / (q : ℝ) = (P1 : ℝ) / (P0 : ℝ) := by
    have hgR : (g : ℝ) ≠ 0 := by positivity
    have hP0R : (P0 : ℝ) = (q : ℝ) * (g : ℝ) := by exact_mod_cast hq_mul.symm
    have hP1R : (P1 : ℝ) = (p : ℝ) * (g : ℝ) := by exact_mod_cast hp_mul.symm
    rw [hP0R, hP1R, mul_div_mul_right _ _ hgR]
  set x : ℝ := c / (m : ℝ)
  have hx : 0 < x := by positivity
  have habs := abs_le.mp hwin
  have hlo : 1 + x / 2 ≤ (p : ℝ) / (q : ℝ) := by
    rw [hratio]
    have hx2 : x / 2 = c / (2 * (m : ℝ)) := by ring
    linarith only [habs.1, hx2]
  have hhi : (p : ℝ) / (q : ℝ) ≤ 1 + 2 * x := by
    rw [hratio]
    have hx2 : x / 2 = c / (2 * (m : ℝ)) := by ring
    linarith only [habs.2, hx2, hx]
  have hlb := c72_den_lower_bound_of_ratio_window hq_pos hx hlo hhi
  have heq : 1 / (2 * x) = (m : ℝ) / (2 * c) := by
    dsimp only [x]
    field_simp
  rw [← heq]
  exact hlb

private lemma c75_plateau_ratio_window {b : ℕ → ℕ} {P0 P1 m0 n0 : ℕ} {c δ : ℝ}
    (hP0 : 0 < P0) (hm0 : 0 < m0) (hc : 0 < c)
    (hr0_lo : 0 ≤ (b n0 : ℝ) / (2 : ℝ) ^ (2 ^ n0))
    (hr0_hi : (b n0 : ℝ) / (2 : ℝ) ^ (2 ^ n0) ≤ 2)
    (hr1_lo : (1 / 2 : ℝ) ≤ (b (n0 + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (n0 + 1)))
    (hu_hi : 1 + c / (m0 : ℝ) ≤ 2)
    (h0 : |(b n0 : ℝ) / (2 : ℝ) ^ (2 ^ n0) - (1 + c / (m0 : ℝ))| ≤ δ)
    (h1 : |(b (n0 + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (n0 + 1)) - (1 + c / (m0 : ℝ))| ≤ δ)
    (hrig_lo : (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 ^ n0))⁻¹ ≤
      (b n0 : ℝ) ^ 2 / (b (n0 + 1) : ℝ) - (P1 : ℝ) / (P0 : ℝ))
    (hrig_hi : (b n0 : ℝ) ^ 2 / (b (n0 + 1) : ℝ) - (P1 : ℝ) / (P0 : ℝ) ≤
      2 * ((2 : ℝ) ^ (2 ^ n0))⁻¹)
    (hsmall : 12 * δ + 2 * ((2 : ℝ) ^ (2 ^ n0))⁻¹ ≤ c / (2 * (m0 : ℝ))) :
    (m0 : ℝ) / (2 * c) ≤ ((P0 / Nat.gcd P0 P1 : ℕ) : ℝ) := by
  have hu_lo : 0 ≤ 1 + c / (m0 : ℝ) := by positivity
  have hrat_eq :
      ((b n0 : ℝ) / (2 : ℝ) ^ (2 ^ n0)) ^ 2 / ((b (n0 + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (n0 + 1))) =
      (b n0 : ℝ) ^ 2 / (b (n0 + 1) : ℝ) := by
    have hpow : ((2 : ℝ) ^ (2 ^ n0)) ^ 2 = (2 : ℝ) ^ (2 ^ (n0 + 1)) := by
      rw [← pow_mul, pow_succ]
    have hne : (2 : ℝ) ^ (2 ^ (n0 + 1)) ≠ 0 := by positivity
    rw [div_pow, hpow, div_div_div_cancel_right₀ hne]
  have happrox_rat : |(b n0 : ℝ) ^ 2 / (b (n0 + 1) : ℝ) - (1 + c / (m0 : ℝ))| ≤ 12 * δ := by
    rw [← hrat_eq]
    exact c73_ratio_sub_bound_of_approx hr0_lo hr0_hi hr1_lo hu_lo hu_hi h0 h1
  have hinv_pos : 0 ≤ ((2 : ℝ) ^ (2 ^ n0))⁻¹ := by positivity
  have hrig_abs : |(b n0 : ℝ) ^ 2 / (b (n0 + 1) : ℝ) - (P1 : ℝ) / (P0 : ℝ)| ≤
      2 * ((2 : ℝ) ^ (2 ^ n0))⁻¹ := by
    rw [abs_le]
    constructor <;> linarith only [hrig_lo, hrig_hi, hinv_pos]
  have hwin : |(P1 : ℝ) / (P0 : ℝ) - (1 + c / (m0 : ℝ))| ≤ c / (2 * (m0 : ℝ)) := by
    have htri :
        |(P1 : ℝ) / (P0 : ℝ) - (1 + c / (m0 : ℝ))| ≤
        |((b n0 : ℝ) ^ 2 / (b (n0 + 1) : ℝ) - (1 + c / (m0 : ℝ)))| +
        |((b n0 : ℝ) ^ 2 / (b (n0 + 1) : ℝ) - (P1 : ℝ) / (P0 : ℝ))| := by
      have hsplit : (P1 : ℝ) / (P0 : ℝ) - (1 + c / (m0 : ℝ)) =
          ((b n0 : ℝ) ^ 2 / (b (n0 + 1) : ℝ) - (1 + c / (m0 : ℝ))) -
          ((b n0 : ℝ) ^ 2 / (b (n0 + 1) : ℝ) - (P1 : ℝ) / (P0 : ℝ)) := by ring
      rw [hsplit]
      exact abs_sub _ _
    linarith only [htri, happrox_rat, hrig_abs, hsmall]
  exact c75_plateau_q_lower_bound hP0 hm0 hc hwin

private lemma c75_plateau_geom_prog_contradiction {P : ℕ → ℕ} {n0 L m0 : ℕ} {c K B : ℝ}
    (hc : 0 < c) (hK : 0 < K) (hL : 1 ≤ L)
    (hpos : ∀ j ≤ L, 0 < P (n0 + j))
    (hgp : ∀ j, j + 2 ≤ L → P (n0 + j) * P (n0 + j + 2) = P (n0 + j + 1) ^ 2)
    (hP_ub : (P n0 : ℝ) ≤ K * Real.exp (B * (L : ℝ)))
    (hq_lb : (m0 : ℝ) / (2 * c) ≤ ((P n0 / Nat.gcd (P n0) (P (n0 + 1)) : ℕ) : ℝ))
    (hm_big : (K + 1) * Real.exp B ≤ (m0 : ℝ) / (2 * c)) :
    False := by
  have hqL_nat : (P n0 / Nat.gcd (P n0) (P (n0 + 1))) ^ L ≤ P n0 := by
    have h := (c71_toy_geom_prog_den_pow_dvd (fun j => P (n0 + j)) L hpos hgp).2.2
    simpa only [add_zero] using h
  have hqL_real : (((P n0 / Nat.gcd (P n0) (P (n0 + 1)) : ℕ) : ℝ) ^ L) ≤ (P n0 : ℝ) := by
    exact_mod_cast hqL_nat
  have hx_nn : 0 ≤ (m0 : ℝ) / (2 * c) := by positivity
  have hpow_le : ((m0 : ℝ) / (2 * c)) ^ L ≤
      ((P n0 / Nat.gcd (P n0) (P (n0 + 1)) : ℕ) : ℝ) ^ L :=
    pow_le_pow_left₀ hx_nn hq_lb L
  have hstrict : K * Real.exp (B * (L : ℝ)) < ((m0 : ℝ) / (2 * c)) ^ L :=
    c74_pow_gt_const_mul_exp (le_of_lt hK) hL hm_big
  exact not_lt_of_ge (le_trans (le_trans hpow_le hqL_real) hP_ub) hstrict

private lemma c75_probe_c57_eps (b : ℕ → ℕ) (n : ℕ) :
    c57_eps b n = (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - 1 := by
  rfl

private def c76_ratRootFloor (a b n : ℕ) : ℕ :=
  ((Finset.range (n + 2)).filter (fun k => k ^ b ≤ (n + 1) ^ a)).sup id

private lemma c76_pow_add_le_succ_pow {x d : ℕ} (hd : 1 ≤ d) :
    x ^ d + x ^ (d - 1) ≤ (x + 1) ^ d := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hsub : e + 1 - 1 = e := by omega
  rw [hsub, pow_succ, pow_succ]
  have h1 : x ^ e * x + x ^ e = x ^ e * (x + 1) := by ring
  rw [h1]
  exact Nat.mul_le_mul_right (x + 1) (Nat.pow_le_pow_left (Nat.le_succ x) e)

private lemma c77_irrational_of_approx_nonpos
    (b m : ℕ → ℕ) (hpos : ∀ n, 0 < b n) (hm_pos : ∀ n, 0 < m n)
    (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    {c C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc : c ≤ 0)
    (hm_rho : Filter.Tendsto (fun n => (m n : ℝ) * ρ ^ n) Filter.atTop (nhds 0))
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - (1 + c / (m n : ℝ))| ≤ C * ρ ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  have hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1) :=
    c74_tendsto_one_of_approx b m hm_top hρ0 hρ1 happrox
  have hC0 : 0 ≤ C := by
    have h0 := happrox 0
    simp only [pow_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  rcases lt_or_eq_of_le hc with hc_neg | rfl
  · have hpos_c : 0 < -c := by linarith
    have hC1 : 0 < C + 1 := by linarith
    have h_ev : ∀ᶠ n in Filter.atTop, (m n : ℝ) * ρ ^ n < (-c) / (C + 1) :=
      hm_rho.eventually (gt_mem_nhds (div_pos hpos_c hC1))
    refine c5_irrational_of_eventually_le_two_pow b hpos hlim ?_
    filter_upwards [h_ev] with n hn
    have hm_r : (0 : ℝ) < (m n : ℝ) := Nat.cast_pos.mpr (hm_pos n)
    have hρn : 0 ≤ ρ ^ n := pow_nonneg hρ0.le n
    have hmul : (m n : ℝ) * (C * ρ ^ n) ≤ -c := by
      have h1 : (C + 1) * ((m n : ℝ) * ρ ^ n) < -c := by
        have := mul_lt_mul_of_pos_left hn hC1
        rwa [mul_div_cancel₀ _ hC1.ne'] at this
      have h2 : (m n : ℝ) * (C * ρ ^ n) ≤ (C + 1) * ((m n : ℝ) * ρ ^ n) := by
        nlinarith [mul_nonneg hm_r.le hρn]
      linarith only [h1, h2]
    have hcrho : C * ρ ^ n ≤ (-c) / (m n : ℝ) := (le_div_iff₀ hm_r).2 (by linarith only [hmul])
    have hub : (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) ≤ 1 := by
      have h1 := (abs_le.mp (happrox n)).2
      rw [neg_div] at hcrho
      linarith only [h1, hcrho]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n) := by positivity
    have hbr : (b n : ℝ) ≤ ((2 ^ (2 ^ n) : ℕ) : ℝ) := by
      have h2 : (b n : ℝ) ≤ (2 : ℝ) ^ (2 ^ n) := (div_le_one hpow_pos).1 hub
      simpa [Nat.cast_pow, Nat.cast_ofNat] using h2
    exact Nat.cast_le.mp hbr
  · have hC1 : 0 < C + 1 := by linarith
    have htend := c72_tendsto_add_two_mul_pow_zero hρ0 hρ1
    have h_ev : ∀ᶠ (n : ℕ) in Filter.atTop, ((n : ℝ) + 2) * ρ ^ n < (1 / 2 : ℝ) / (C + 1) :=
      htend.eventually (gt_mem_nhds (by positivity))
    have habs : ∀ᶠ n in Filter.atTop, |c57_eps b n| ≤ (1 / 2 : ℝ) / ((n : ℝ) + 1) := by
      filter_upwards [h_ev] with n hn
      have hρn : 0 ≤ ρ ^ n := pow_nonneg hρ0.le n
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : (C + 1) * (((n : ℝ) + 2) * ρ ^ n) < (1 / 2 : ℝ) := by
        have := mul_lt_mul_of_pos_left hn hC1
        rwa [mul_div_cancel₀ _ hC1.ne'] at this
      have h2 : ((n : ℝ) + 1) * (C * ρ ^ n) ≤ (C + 1) * (((n : ℝ) + 2) * ρ ^ n) := by
        have hstep : ((n : ℝ) + 1) * C ≤ (C + 1) * ((n : ℝ) + 2) := by nlinarith
        have := mul_le_mul_of_nonneg_right hstep hρn
        linarith only [this]
      have h3 : C * ρ ^ n ≤ (1 / 2 : ℝ) / ((n : ℝ) + 1) :=
        (le_div_iff₀ hn1).2 (by linarith only [h1, h2])
      have h4 := happrox n
      simp only [zero_div, add_zero] at h4
      rw [c75_probe_c57_eps]
      exact le_trans h4 h3
    have hub : ∀ᶠ n in Filter.atTop, c57_eps b n ≤ (1 / 2 : ℝ) / ((n : ℝ) + 1) := by
      filter_upwards [habs] with n hn
      exact le_trans (le_abs_self _) hn
    exact c61_irrational_of_subharmonic_upper_envelope b hpos hlim (by norm_num) (by norm_num) hub habs

private lemma c77_eventually_const_mul_pow_le_mid_pow
    {A ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ᶠ k : ℕ in Filter.atTop, A * ρ ^ k ≤ ((ρ + 1) / 2) ^ k := by
  let ρ' : ℝ := (ρ + 1) / 2
  have hρ'0 : 0 < ρ' := by dsimp [ρ']; linarith
  have hdiv_nonneg : 0 ≤ ρ / ρ' := div_nonneg hρ0.le hρ'0.le
  have hdiv_lt : ρ / ρ' < 1 := (div_lt_one hρ'0).2 (by dsimp [ρ']; linarith)
  have ht0 : Filter.Tendsto (fun k : ℕ => (ρ / ρ') ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hdiv_nonneg hdiv_lt
  have htA : Filter.Tendsto (fun k : ℕ => A * (ρ / ρ') ^ k) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using ht0.const_mul A
  filter_upwards [htA.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with k hk
  have hρ'k : 0 < ρ' ^ k := pow_pos hρ'0 k
  have hmul : A * (ρ / ρ') ^ k * ρ' ^ k ≤ 1 * ρ' ^ k :=
    mul_le_mul_of_nonneg_right hk.le hρ'k.le
  have hrew : (ρ / ρ') ^ k * ρ' ^ k = ρ ^ k := by
    rw [div_pow, div_mul_cancel₀ _ hρ'k.ne']
  rw [mul_assoc, hrew, one_mul] at hmul
  exact hmul

private lemma c77_eventually_ratio_window_small
    (m : ℕ → ℕ) (hm_pos : ∀ n, 0 < m n)
    {c C ρ : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hρ0 : 0 < ρ)
    (hm_rho : Filter.Tendsto (fun n => (m n : ℝ) * ρ ^ n) Filter.atTop (nhds 0)) :
    ∀ᶠ k : ℕ in Filter.atTop,
      12 * (C * ρ ^ k) + 2 * ((2 : ℝ) ^ (2 ^ k))⁻¹ ≤ c / (2 * (m k : ℝ)) := by
  have hD : 0 < 12 * C + 1 := by linarith
  have h1 := c69_two_mul_inv_two_pow_two_pow_le_pow hρ0
  have h2 : ∀ᶠ k : ℕ in Filter.atTop, (m k : ℝ) * ρ ^ k < c / (2 * (12 * C + 1)) :=
    hm_rho.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h1, h2] with k hk1 hk2
  have hmk : (0 : ℝ) < (m k : ℝ) := Nat.cast_pos.mpr (hm_pos k)
  have hmul : ((12 * C + 1) * ρ ^ k) * (2 * (m k : ℝ)) ≤ c := by
    have hstep := mul_lt_mul_of_pos_left hk2 (show (0 : ℝ) < 2 * (12 * C + 1) by positivity)
    rw [mul_div_cancel₀ _ (by positivity : (2 * (12 * C + 1) : ℝ) ≠ 0)] at hstep
    have heq : ((12 * C + 1) * ρ ^ k) * (2 * (m k : ℝ)) = (2 * (12 * C + 1)) * ((m k : ℝ) * ρ ^ k) := by ring
    linarith only [hstep, heq]
  have hbound : (12 * C + 1) * ρ ^ k ≤ c / (2 * (m k : ℝ)) :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m k : ℝ))).2 hmul
  have hexp : 12 * (C * ρ ^ k) + ρ ^ k = (12 * C + 1) * ρ ^ k := by ring
  linarith only [hk1, hbound, hexp]

private lemma c78_eventually_ratio_in_half_two (b : ℕ → ℕ)
    (hlim : Filter.Tendsto (fun n : ℕ => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1)) :
    ∀ᶠ k : ℕ in Filter.atTop,
      (1 / 2 : ℝ) ≤ (b k : ℝ) / (2 : ℝ) ^ (2 ^ k) ∧
      (b k : ℝ) / (2 : ℝ) ^ (2 ^ k) ≤ 2 := by
  rcases Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num) with ⟨N, hN⟩
  refine Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
  have hdist := hN k hk
  rw [Real.dist_eq] at hdist
  have habs := abs_lt.mp hdist
  constructor
  · linarith only [habs.1]
  · linarith only [habs.2]

private lemma c78_eventually_one_add_div_le_two (m : ℕ → ℕ)
    (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in Filter.atTop, 1 + c / (m k : ℝ) ≤ 2 := by
  rcases Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hm_top (Nat.ceil c + 1)) with ⟨N, hN⟩
  refine Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
  have hmk_nat : Nat.ceil c + 1 ≤ m k := hN k hk
  have hmk_ge : c ≤ (m k : ℝ) := by
    have h1 : c ≤ (Nat.ceil c : ℝ) := Nat.le_ceil c
    have h2 : (Nat.ceil c : ℝ) ≤ (m k : ℝ) := by
      exact_mod_cast (Nat.le_trans (Nat.le_succ _) hmk_nat)
    exact le_trans h1 h2
  have hmk_pos : (0 : ℝ) < (m k : ℝ) := lt_of_lt_of_le hc hmk_ge
  have hdiv : c / (m k : ℝ) ≤ 1 := (div_le_one hmk_pos).mpr hmk_ge
  linarith only [hdiv]

private lemma c78_eventually_m_div_ge (m : ℕ → ℕ)
    (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    {c K B : ℝ} (hc : 0 < c) :
    ∀ᶠ k : ℕ in Filter.atTop, (K + 1) * Real.exp (c * B) ≤ (m k : ℝ) / (2 * c) := by
  let M : ℕ := Nat.ceil (((K + 1) * Real.exp (c * B)) * (2 * c))
  rcases Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hm_top M) with ⟨N, hN⟩
  refine Filter.eventually_atTop.mpr ⟨N, fun k hk => ?_⟩
  have h1 : ((K + 1) * Real.exp (c * B)) * (2 * c) ≤ (M : ℝ) := Nat.le_ceil _
  have h2 : (M : ℝ) ≤ (m k : ℝ) := by exact_mod_cast hN k hk
  exact (le_div_iff₀ (by positivity)).mpr (le_trans h1 h2)

private lemma c78_plateau_eventually_setup (b u v m : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n) (hm_pos : ∀ n, 0 < m n)
    (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (hsum : ∀ n, (∑' k, (1 : ℝ) / (b (n + k) : ℝ)) = (u n : ℝ) / (v n : ℝ))
    (hlt : ∀ n, v n < u n * b n)
    (hu_step : ∀ n, u (n + 1) = (u n * b n - v n) / Nat.gcd (u n * b n - v n) (v n * b n))
    (hv_step : ∀ n, v (n + 1) = v n * b n / Nat.gcd (u n * b n - v n) (v n * b n))
    {c C ρ B : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hm_rho : Filter.Tendsto (fun n => (m n : ℝ) * ρ ^ n) Filter.atTop (nhds 0))
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - (1 + c / (m n : ℝ))| ≤ C * ρ ^ n) :
    ∃ N : ℕ, ∃ K : ℝ, 0 < K ∧ ∀ k ≥ N,
      ((1 / 2 : ℝ) ≤ (b k : ℝ) / (2 : ℝ) ^ (2 ^ k) ∧ (b k : ℝ) / (2 : ℝ) ^ (2 ^ k) ≤ 2) ∧
      (1 + c / (m k : ℝ) ≤ 2) ∧
      (12 * (C * ρ ^ k) + 2 * ((2 : ℝ) ^ (2 ^ k))⁻¹ ≤ c / (2 * (m k : ℝ))) ∧
      ((24 * C) * ρ ^ k ≤ ((ρ + 1) / 2) ^ k) ∧
      (|c69_kappa b k| ≤ ((ρ + 1) / 2) ^ k →
        c5_P b u v k * c5_P b u v (k + 2) = c5_P b u v (k + 1) ^ 2) ∧
      ((1 / 2 : ℝ) * ((2 : ℝ) ^ (2 ^ k))⁻¹ ≤
          (b k : ℝ) ^ 2 / (b (k + 1) : ℝ) - (c5_P b u v (k + 1) : ℝ) / (c5_P b u v k : ℝ) ∧
        (b k : ℝ) ^ 2 / (b (k + 1) : ℝ) - (c5_P b u v (k + 1) : ℝ) / (c5_P b u v k : ℝ) ≤
          2 * ((2 : ℝ) ^ (2 ^ k))⁻¹) ∧
      (c5_P b u v k : ℝ) ≤ K * Real.exp (c * ∑ j ∈ Finset.range k, (1 : ℝ) / (m j : ℝ)) ∧
      (K + 1) * Real.exp (c * B) ≤ (m k : ℝ) / (2 * c) := by
  have hmid0 : (0 : ℝ) < (ρ + 1) / 2 := by linarith only [hρ0]
  have hmid1 : (ρ + 1) / 2 < 1 := by linarith only [hρ1]
  rcases c72_P_le_const_mul_exp_sum b u v m hpos hlim hu hv hsum hlt hu_step hv_step
      hm_pos c C ρ hC hρ0 hρ1 (Filter.Eventually.of_forall happrox) with ⟨K, hK, hP_ev⟩
  have h1 := c78_eventually_ratio_in_half_two b hlim
  have h2 := c78_eventually_one_add_div_le_two m hm_top hc
  have h3 := c77_eventually_ratio_window_small m hm_pos hc hC hρ0 hm_rho
  have h4 := c77_eventually_const_mul_pow_le_mid_pow (A := 24 * C) hρ0 hρ1
  have h5 := c72_P_pinhole_of_uv b u v hpos hlim hu hv hsum hlt hu_step hv_step hmid0 hmid1
  have h6 := c69_P_ratio_rigidity_bounds b u v hpos hlim hu hv hsum hlt hu_step hv_step
  have h7 : ∀ᶠ k : ℕ in Filter.atTop,
      (c5_P b u v k : ℝ) ≤ K * Real.exp (c * ∑ j ∈ Finset.range k, (1 : ℝ) / (m j : ℝ)) := by
    refine hP_ev.mono fun k hk => ?_
    rwa [max_eq_left (le_of_lt hc)] at hk
  have h8 := c78_eventually_m_div_ge m hm_top (K := K) (B := B) hc
  have hall := ((((((h1.and h2).and h3).and h4).and h5).and h6).and h7).and h8
  rcases Filter.eventually_atTop.mp hall with ⟨N, hN⟩
  refine ⟨N, K, hK, fun k hk => ?_⟩
  rcases hN k hk with ⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩

private lemma c78_plateau_pos_contradiction (b m : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n) (hm_pos : ∀ n, 0 < m n)
    (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    {c C ρ B : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc : 0 < c)
    (hm_rho : Filter.Tendsto (fun n => (m n : ℝ) * ρ ^ n) Filter.atTop (nhds 0))
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - (1 + c / (m n : ℝ))| ≤ C * ρ ^ n)
    (hplat : ∀ N : ℕ, ∃ n0 ≥ N, ∃ L ≥ 1,
      (∀ j ≤ L, m (n0 + j) = m n0) ∧
      (∑ k ∈ Finset.range n0, (1 : ℝ) / (m k : ℝ)) ≤ B * (L : ℝ)) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  have hC : 0 ≤ C := by
    have h0 := happrox 0
    simp only [pow_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  have hlim := c74_tendsto_one_of_approx b m hm_top hρ0 hρ1 happrox
  have hsumm := c74_summable_inv_of_tendsto_one b hpos hlim
  by_contra hnot
  rw [Irrational, Set.mem_range, not_not] at hnot
  rcases hnot with ⟨q, hq⟩
  rcases c2_reduced_tail_exists b hpos hsumm q hq.symm with
    ⟨u, v, hu, hv, _, hsum, hlt, hu_step, hv_step⟩
  rcases c78_plateau_eventually_setup b u v m hpos hm_pos hm_top hlim hu hv hsum hlt
      hu_step hv_step hc hC hρ0 hρ1 hm_rho happrox (B := B) with ⟨N, K, hK, hN⟩
  rcases hplat N with ⟨n0, hn0, L, hL, hconst, hpref⟩
  have hgp : ∀ j, j + 2 ≤ L →
      c5_P b u v (n0 + j) * c5_P b u v (n0 + j + 2) = c5_P b u v (n0 + j + 1) ^ 2 := by
    intro j hj
    have h0 := hN (n0 + j) (by omega)
    have h1 := hN (n0 + j + 1) (by omega)
    have h2 := hN (n0 + j + 2) (by omega)
    have hm0 : m (n0 + j) = m n0 := hconst j (by omega)
    have hm1 : m (n0 + j + 1) = m n0 := by simpa only [Nat.add_assoc] using hconst (j + 1) (by omega)
    have hm2 : m (n0 + j + 2) = m n0 := by simpa only [Nat.add_assoc] using hconst (j + 2) (by omega)
    have hap0 : |(b (n0 + j) : ℝ) / (2 : ℝ) ^ (2 ^ (n0 + j)) - (1 + c / (m n0 : ℝ))| ≤
        C * ρ ^ (n0 + j) := by simpa only [hm0] using happrox (n0 + j)
    have hap1 : |(b (n0 + j + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (n0 + j + 1)) - (1 + c / (m n0 : ℝ))| ≤
        C * ρ ^ (n0 + j) := by
      have ha := happrox (n0 + j + 1)
      rw [hm1] at ha
      exact le_trans ha (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (le_of_lt hρ0) (le_of_lt hρ1) (Nat.le_succ _)) hC)
    have hap2 : |(b (n0 + j + 2) : ℝ) / (2 : ℝ) ^ (2 ^ (n0 + j + 2)) - (1 + c / (m n0 : ℝ))| ≤
        C * ρ ^ (n0 + j) := by
      have ha := happrox (n0 + j + 2)
      rw [hm2] at ha
      exact le_trans ha (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (le_of_lt hρ0) (le_of_lt hρ1) (by omega)) hC)
    have hu_lo : (0 : ℝ) ≤ 1 + c / (m n0 : ℝ) := by positivity
    have hu_hi : 1 + c / (m n0 : ℝ) ≤ 2 := (hN n0 hn0).2.1
    have hkap := c74_kappa_abs_le_of_plateau b h0.1.1 h0.1.2 h1.1.1 h1.1.2 h2.1.1
      hu_lo hu_hi hap0 hap1 hap2
    have hkap' : |c69_kappa b (n0 + j)| ≤ ((ρ + 1) / 2) ^ (n0 + j) := by
      have hmul : 24 * (C * ρ ^ (n0 + j)) = (24 * C) * ρ ^ (n0 + j) := by ring
      exact le_trans hkap (hmul ▸ h0.2.2.2.1)
    exact h0.2.2.2.2.1 hkap'
  have h0 := hN n0 hn0
  have h1 := hN (n0 + 1) (by omega)
  have hap1 : |(b (n0 + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (n0 + 1)) - (1 + c / (m n0 : ℝ))| ≤
      C * ρ ^ n0 := by
    have ha := happrox (n0 + 1)
    rw [hconst 1 hL] at ha
    exact le_trans ha (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (le_of_lt hρ0) (le_of_lt hρ1) (Nat.le_succ _)) hC)
  have hq_lb := c75_plateau_ratio_window (c5_P_pos b u v hpos hu hv n0) (hm_pos n0) hc
    (le_trans (by norm_num) h0.1.1) h0.1.2 h1.1.1 h0.2.1 (happrox n0) hap1
    h0.2.2.2.2.2.1.1 h0.2.2.2.2.2.1.2 h0.2.2.1
  have hP_ub : (c5_P b u v n0 : ℝ) ≤ K * Real.exp ((c * B) * (L : ℝ)) := by
    refine le_trans h0.2.2.2.2.2.2.1 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_of_lt hK))
    calc c * ∑ j ∈ Finset.range n0, (1 : ℝ) / (m j : ℝ)
        ≤ c * (B * (L : ℝ)) := mul_le_mul_of_nonneg_left hpref (le_of_lt hc)
      _ = (c * B) * (L : ℝ) := by ring
  exact c75_plateau_geom_prog_contradiction hc hK hL
    (fun j _ => c5_P_pos b u v hpos hu hv (n0 + j)) hgp hP_ub hq_lb h0.2.2.2.2.2.2.2

private theorem c78_irrational_of_plateau_ratio_explosion (b m : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n) (hm_pos : ∀ n, 0 < m n)
    (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    {c C ρ B : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hm_rho : Filter.Tendsto (fun n => (m n : ℝ) * ρ ^ n) Filter.atTop (nhds 0))
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - (1 + c / (m n : ℝ))| ≤ C * ρ ^ n)
    (hplat : ∀ N : ℕ, ∃ n0 ≥ N, ∃ L ≥ 1,
      (∀ j ≤ L, m (n0 + j) = m n0) ∧
      (∑ k ∈ Finset.range n0, (1 : ℝ) / (m k : ℝ)) ≤ B * (L : ℝ)) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  rcases le_or_gt c 0 with hc | hc
  · exact c77_irrational_of_approx_nonpos b m hpos hm_pos hm_top hρ0 hρ1 hc hm_rho happrox
  · exact c78_plateau_pos_contradiction b m hpos hm_pos hm_top hρ0 hρ1 hc hm_rho happrox hplat

private lemma c78_tendsto_mul_pow_zero_of_le_add_two (m : ℕ → ℕ)
    (hle : ∀ n, m n ≤ n + 2) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto (fun n : ℕ => (m n : ℝ) * ρ ^ n) Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) (c72_tendsto_add_two_mul_pow_zero hρ0 hρ1)
  have hle' : (m n : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hle n
  exact mul_le_mul_of_nonneg_right hle' (pow_nonneg (le_of_lt hρ0) n)

private theorem c78_irrational_of_log2_perturbation_all_real (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n) {c C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) -
        (1 + c / ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ))| ≤ C * ρ ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  have hm_pos : ∀ n, 0 < Nat.log 2 (n + 2) + 1 := fun n => Nat.succ_pos _
  have hm_le : ∀ n, Nat.log 2 (n + 2) + 1 ≤ n + 2 := fun n =>
    Nat.succ_le_of_lt (Nat.log_lt_self 2 (by omega))
  have hm_rho := c78_tendsto_mul_pow_zero_of_le_add_two
    (fun n => Nat.log 2 (n + 2) + 1) hm_le hρ0 hρ1
  exact c78_irrational_of_plateau_ratio_explosion b (fun n => Nat.log 2 (n + 2) + 1)
    hpos hm_pos c72_log2_plateau.1 hρ0 hρ1 hm_rho happrox c72_log2_plateau.2

private theorem c78_irrational_of_sqrt_floor_perturbation_all_real (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n) {c C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) -
        (1 + c / ((Nat.sqrt (n + 1) : ℕ) : ℝ))| ≤ C * ρ ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  have hm_pos : ∀ n, 0 < Nat.sqrt (n + 1) := fun n => Nat.sqrt_pos.mpr (Nat.succ_pos n)
  have hm_le : ∀ n, Nat.sqrt (n + 1) ≤ n + 2 := fun n =>
    le_trans (Nat.sqrt_le_self (n + 1)) (Nat.le_succ _)
  have hm_rho := c78_tendsto_mul_pow_zero_of_le_add_two
    (fun n => Nat.sqrt (n + 1)) hm_le hρ0 hρ1
  exact c78_irrational_of_plateau_ratio_explosion b (fun n => Nat.sqrt (n + 1))
    hpos hm_pos c72_sqrt_plateau.1 hρ0 hρ1 hm_rho happrox c72_sqrt_plateau.2

private lemma c79_ratRootFloor_spec (a d : ℕ) (ha : 1 ≤ a) (had : a < d) :
    (∀ n, 1 ≤ c76_ratRootFloor a d n ∧ c76_ratRootFloor a d n ≤ n + 1) ∧
    (∀ n, (c76_ratRootFloor a d n) ^ d ≤ (n + 1) ^ a) ∧
    (∀ n k, k ≤ n + 1 → k ^ d ≤ (n + 1) ^ a → k ≤ c76_ratRootFloor a d n) ∧
    Filter.Tendsto (c76_ratRootFloor a d) Filter.atTop Filter.atTop := by
  have hmem : ∀ n k, k ∈ (Finset.range (n + 2)).filter (fun k => k ^ d ≤ (n + 1) ^ a) ↔
      k ≤ n + 1 ∧ k ^ d ≤ (n + 1) ^ a := by
    intro n k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have h1mem : ∀ n, 1 ∈ (Finset.range (n + 2)).filter (fun k => k ^ d ≤ (n + 1) ^ a) := by
    intro n
    rw [hmem]
    refine ⟨by omega, ?_⟩
    rw [one_pow]
    exact Nat.one_le_pow a (n + 1) (by omega)
  have hle : ∀ n k, k ≤ n + 1 → k ^ d ≤ (n + 1) ^ a → k ≤ c76_ratRootFloor a d n := by
    intro n k hk1 hk2
    unfold c76_ratRootFloor
    exact Finset.le_sup (f := id) ((hmem n k).2 ⟨hk1, hk2⟩)
  have hsup_mem : ∀ n, c76_ratRootFloor a d n ∈
      (Finset.range (n + 2)).filter (fun k => k ^ d ≤ (n + 1) ^ a) := by
    intro n
    unfold c76_ratRootFloor
    obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup _ ⟨1, h1mem n⟩ id
    rw [hkeq]
    exact hk
  refine ⟨fun n => ⟨hle n 1 (by omega) (by rw [one_pow]; exact Nat.one_le_pow _ _ (by omega)),
      ((hmem n _).1 (hsup_mem n)).1⟩,
    fun n => ((hmem n _).1 (hsup_mem n)).2,
    hle, ?_⟩
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨M ^ d, fun n hn => ?_⟩
  apply hle n M
  · have hMd : M ≤ M ^ d := Nat.le_self_pow (by omega) M
    omega
  · exact le_trans (by omega : M ^ d ≤ n + 1) (Nat.le_self_pow (by omega) (n + 1))

private lemma c79_add_pow_le_of_le {x y d : ℕ} (hy : y ≤ x) (hd : 1 ≤ d) :
    (x + y) ^ d ≤ x ^ d + (2 ^ d - 1) * x ^ (d - 1) * y := by
  induction d with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [zero_add, pow_one, Nat.sub_self, pow_zero, mul_one]
      omega
    | succ m =>
      have hk : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hih := ih hk
      have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ (x + y) (m + 1)]
      calc (x + y) ^ (m + 1) * (x + y)
          ≤ (x ^ (m + 1) + (2 ^ (m + 1) - 1) * x ^ m * y) * (x + y) :=
            Nat.mul_le_mul_right (x + y) hih
        _ = x ^ (m + 2) + x ^ (m + 1) * y + (2 ^ (m + 1) - 1) * x ^ m * y * (x + y) := by ring
        _ ≤ x ^ (m + 2) + x ^ (m + 1) * y + (2 ^ (m + 1) - 1) * x ^ m * y * (2 * x) := by
            gcongr; omega
        _ = x ^ (m + 2) + (1 + 2 * (2 ^ (m + 1) - 1)) * x ^ (m + 1) * y := by ring
        _ = x ^ (m + 2) + (2 ^ (m + 2) - 1) * x ^ (m + 1) * y := by
            have hpow : 1 + 2 * (2 ^ (m + 1) - 1) = 2 ^ (m + 2) - 1 := by
              have h2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
              omega
            rw [hpow]

private lemma c79_ratRootFloor_prefix_sum_le (a d : ℕ) (ha : 1 ≤ a) (had : a < d) (t : ℕ) (ht : 1 ≤ t) :
    (∑ k ∈ Finset.range (t ^ d - 1), (1 : ℝ) / (c76_ratRootFloor a d k : ℝ)) ≤
      (2 ^ d : ℝ) * (t : ℝ) ^ (d - a) := by
  have hspec := c79_ratRootFloor_spec a d ha had
  have hblock : ∀ m : ℕ, 1 ≤ m →
      (∑ k ∈ Finset.range (m ^ d - 1), (1 : ℝ) / (c76_ratRootFloor a d k : ℝ)) ≤
        (2 ^ d : ℝ) * ∑ s ∈ Finset.Ico 1 m, (s : ℝ) ^ (d - 1 - a) := by
    intro m hm
    induction m with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero =>
        simp only [zero_add, one_pow, Nat.sub_self, Finset.range_zero, Finset.sum_empty,
          Finset.Ico_self, mul_zero, le_refl]
      | succ q =>
        set s := q + 1
        have hs : 1 ≤ s := Nat.succ_le_succ (Nat.zero_le q)
        have hsd : 1 ≤ s ^ d := Nat.one_le_pow d s hs
        have hmono : s ^ d ≤ (s + 1) ^ d := Nat.pow_le_pow_left (by omega) d
        have hle_sub : s ^ d - 1 ≤ (s + 1) ^ d - 1 := Nat.sub_le_sub_right hmono 1
        rw [← Finset.sum_range_add_sum_Ico _ hle_sub, Finset.sum_Ico_succ_top hs, mul_add]
        have hterm : (∑ k ∈ Finset.Ico (s ^ d - 1) ((s + 1) ^ d - 1),
            (1 : ℝ) / (c76_ratRootFloor a d k : ℝ)) ≤ (2 ^ d : ℝ) * (s : ℝ) ^ (d - 1 - a) := by
          have hpt : ∀ k ∈ Finset.Ico (s ^ d - 1) ((s + 1) ^ d - 1),
              (1 : ℝ) / (c76_ratRootFloor a d k : ℝ) ≤ (1 : ℝ) / ((s : ℝ) ^ a) := by
            intro k hk
            rw [Finset.mem_Ico] at hk
            have hk1 : s ^ d ≤ k + 1 := by omega
            have hmk : s ^ a ≤ c76_ratRootFloor a d k := by
              apply hspec.2.2.1 k (s ^ a)
              · exact le_trans (Nat.pow_le_pow_right hs (le_of_lt had)) hk1
              · rw [← pow_mul, mul_comm, pow_mul]
                exact Nat.pow_le_pow_left hk1 a
            have hsa_pos : (0 : ℝ) < (s : ℝ) ^ a := by positivity
            have hmk_r : (s : ℝ) ^ a ≤ (c76_ratRootFloor a d k : ℝ) := by exact_mod_cast hmk
            exact one_div_le_one_div_of_le hsa_pos hmk_r
          calc ∑ k ∈ Finset.Ico (s ^ d - 1) ((s + 1) ^ d - 1), (1 : ℝ) / (c76_ratRootFloor a d k : ℝ)
              ≤ ∑ _k ∈ Finset.Ico (s ^ d - 1) ((s + 1) ^ d - 1), (1 : ℝ) / ((s : ℝ) ^ a) :=
                Finset.sum_le_sum hpt
            _ = (((s + 1) ^ d - s ^ d : ℕ) : ℝ) * ((1 : ℝ) / ((s : ℝ) ^ a)) := by
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
                have hdiff : ((s + 1) ^ d - 1) - (s ^ d - 1) = (s + 1) ^ d - s ^ d := by omega
                rw [hdiff]
            _ ≤ ((2 ^ d * s ^ (d - 1) : ℕ) : ℝ) * ((1 : ℝ) / ((s : ℝ) ^ a)) := by
                have hinc := c79_add_pow_le_of_le (x := s) (y := 1) (d := d) hs (by omega)
                have hsub : (s + 1) ^ d - s ^ d ≤ 2 ^ d * s ^ (d - 1) := by
                  have h2 : 2 ^ d - 1 ≤ 2 ^ d := Nat.sub_le _ _
                  have h3 : (2 ^ d - 1) * s ^ (d - 1) * 1 ≤ 2 ^ d * s ^ (d - 1) := by
                    rw [mul_one]; exact Nat.mul_le_mul_right _ h2
                  omega
                gcongr
            _ = (2 ^ d : ℝ) * (s : ℝ) ^ (d - 1 - a) := by
                push_cast
                have hs0 : (s : ℝ) ≠ 0 := by positivity
                have hexp : (s : ℝ) ^ (d - 1) = (s : ℝ) ^ (d - 1 - a) * (s : ℝ) ^ a := by
                  rw [← pow_add]
                  congr 1
                  omega
                rw [hexp]
                field_simp [hs0]
        exact add_le_add (ih hs) hterm
  calc (∑ k ∈ Finset.range (t ^ d - 1), (1 : ℝ) / (c76_ratRootFloor a d k : ℝ))
      ≤ (2 ^ d : ℝ) * ∑ s ∈ Finset.Ico 1 t, (s : ℝ) ^ (d - 1 - a) := hblock t ht
    _ ≤ (2 ^ d : ℝ) * ∑ _s ∈ Finset.Ico 1 t, (t : ℝ) ^ (d - 1 - a) := by
        gcongr with s hs
        rw [Finset.mem_Ico] at hs
        exact_mod_cast le_of_lt hs.2
    _ = (2 ^ d : ℝ) * (((t - 1 : ℕ) : ℝ) * (t : ℝ) ^ (d - 1 - a)) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ (2 ^ d : ℝ) * ((t : ℝ) * (t : ℝ) ^ (d - 1 - a)) := by
        have hsubt : t - 1 ≤ t := Nat.sub_le t 1
        gcongr
    _ = (2 ^ d : ℝ) * (t : ℝ) ^ (d - a) := by
        rw [← pow_succ']
        congr 2
        omega

private lemma c79_ratRootFloor_plateau_and_sum_bound (a d : ℕ) (ha : 1 ≤ a) (had : a < d) :
    ∃ B : ℝ, ∀ N : ℕ, ∃ n0 ≥ N, ∃ L ≥ 1,
      (∀ j ≤ L, c76_ratRootFloor a d (n0 + j) = c76_ratRootFloor a d n0) ∧
      (∑ k ∈ Finset.range n0, (1 : ℝ) / (c76_ratRootFloor a d k : ℝ)) ≤ B * (L : ℝ) := by
  have hspec := c79_ratRootFloor_spec a d ha had
  refine ⟨(2 ^ (a + d + 1) : ℝ), fun N => ?_⟩
  set t := max (N + 2) (2 ^ (a + 1))
  have htN : N + 2 ≤ t := le_max_left _ _
  have ht2 : 2 ^ (a + 1) ≤ t := le_max_right _ _
  have ht1 : 1 ≤ t := by omega
  have htd1 : 1 ≤ t ^ d := Nat.one_le_pow d t ht1
  have hpow_da : 2 ^ (a + 1) ≤ t ^ (d - a) :=
    le_trans ht2 (Nat.le_self_pow (by omega) t)
  set n0 := t ^ d - 1
  set L := t ^ (d - a) / 2 ^ a
  have hL1 : 1 ≤ L := by
    have h2a_pos : 0 < 2 ^ a := Nat.pos_of_ne_zero (by positivity)
    have hge : 1 * 2 ^ a ≤ t ^ (d - a) := by
      have : 2 ^ a ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact (Nat.le_div_iff_mul_le h2a_pos).2 hge
  have hn0N : N ≤ n0 := by
    have ht_le : t ≤ t ^ d := Nat.le_self_pow (by omega) t
    omega
  have hplat_val : ∀ j ≤ L, c76_ratRootFloor a d (n0 + j) = t ^ a := by
    intro j hj
    have hnj1 : n0 + j + 1 = t ^ d + j := by omega
    have hlo : t ^ a ≤ c76_ratRootFloor a d (n0 + j) := by
      apply hspec.2.2.1 (n0 + j) (t ^ a)
      · have hta_le : t ^ a ≤ t ^ d := Nat.pow_le_pow_right ht1 (le_of_lt had)
        omega
      · rw [hnj1, ← pow_mul, mul_comm, pow_mul]
        exact Nat.pow_le_pow_left (Nat.le_add_right _ _) a
    have hhi : c76_ratRootFloor a d (n0 + j) ≤ t ^ a := by
      by_contra hgt
      have hge1 : t ^ a + 1 ≤ c76_ratRootFloor a d (n0 + j) := by omega
      have hle_m : (t ^ a + 1) ^ d ≤ (t ^ d + j) ^ a := by
        rw [← hnj1]
        exact le_trans (Nat.pow_le_pow_left hge1 d) (hspec.2.1 (n0 + j))
      have hj_le_td : j ≤ t ^ d := by
        have hL_le : L ≤ t ^ (d - a) := Nat.div_le_self _ _
        have hda_le : t ^ (d - a) ≤ t ^ d := Nat.pow_le_pow_right ht1 (Nat.sub_le d a)
        omega
      have hinc := c79_add_pow_le_of_le (x := t ^ d) (y := j) (d := a) hj_le_td ha
      have hmul_lt : (2 ^ a - 1) * j < t ^ (d - a) := by
        have h2a_pos : 0 < 2 ^ a := Nat.pos_of_ne_zero (by positivity)
        have h2a_j : 2 ^ a * j ≤ t ^ (d - a) := by
          calc 2 ^ a * j ≤ 2 ^ a * L := Nat.mul_le_mul_left _ hj
            _ ≤ t ^ (d - a) := Nat.mul_div_le _ _
        by_cases hj0 : j = 0
        · rw [hj0, mul_zero]; exact Nat.one_le_pow _ _ ht1
        · have hjpos : 0 < j := Nat.pos_of_ne_zero hj0
          have hlt1 : (2 ^ a - 1) * j < 2 ^ a * j :=
            Nat.mul_lt_mul_of_pos_right (Nat.sub_lt h2a_pos (by omega)) hjpos
          omega
      have hpow_eq : (t ^ d) ^ (a - 1) * t ^ (d - a) = (t ^ a) ^ (d - 1) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        zify [ha, le_of_lt had, (by omega : 1 ≤ d)]
        ring
      have htd_pos : 0 < (t ^ d) ^ (a - 1) := Nat.one_le_pow _ _ htd1
      have hstrict : (2 ^ a - 1) * (t ^ d) ^ (a - 1) * j < (t ^ a) ^ (d - 1) := by
        rw [← hpow_eq]
        calc (2 ^ a - 1) * (t ^ d) ^ (a - 1) * j
            = (t ^ d) ^ (a - 1) * ((2 ^ a - 1) * j) := by ring
          _ < (t ^ d) ^ (a - 1) * t ^ (d - a) := Nat.mul_lt_mul_of_pos_left hmul_lt htd_pos
      have hmain : (t ^ d) ^ a = (t ^ a) ^ d := by rw [← pow_mul, ← pow_mul, mul_comm]
      have hsucc := c76_pow_add_le_succ_pow (x := t ^ a) (d := d) (by omega)
      omega
    omega
  refine ⟨n0, hn0N, L, hL1, ?_, ?_⟩
  · intro j hj
    have h0 := hplat_val 0 (Nat.zero_le L)
    rw [add_zero] at h0
    rw [hplat_val j hj, h0]
  · have hsum := c79_ratRootFloor_prefix_sum_le a d ha had t ht1
    have ht_le_L : t ^ (d - a) ≤ 2 ^ (a + 1) * L := by
      have h2a_pos : 0 < 2 ^ a := Nat.pos_of_ne_zero (by positivity)
      have hmod : t ^ (d - a) % 2 ^ a < 2 ^ a := Nat.mod_lt _ h2a_pos
      have hdiv : 2 ^ a * L + t ^ (d - a) % 2 ^ a = t ^ (d - a) := Nat.div_add_mod _ _
      have h1L : 2 ^ a ≤ 2 ^ a * L := Nat.le_mul_of_pos_right _ hL1
      have h2a1 : 2 ^ (a + 1) * L = 2 ^ a * L + 2 ^ a * L := by ring
      omega
    have ht_le_L_r : (t : ℝ) ^ (d - a) ≤ (2 ^ (a + 1) : ℝ) * (L : ℝ) := by exact_mod_cast ht_le_L
    calc (∑ k ∈ Finset.range n0, (1 : ℝ) / (c76_ratRootFloor a d k : ℝ))
        ≤ (2 ^ d : ℝ) * (t : ℝ) ^ (d - a) := hsum
      _ ≤ (2 ^ d : ℝ) * ((2 ^ (a + 1) : ℝ) * (L : ℝ)) := by gcongr
      _ = (2 ^ (a + d + 1) : ℝ) * (L : ℝ) := by rw [← mul_assoc, ← pow_add]; congr 2; omega

private theorem c79_irrational_of_subharmonic_rat_plateau_all_real (b : ℕ → ℕ) (a d : ℕ)
    (ha : 1 ≤ a) (had : a < d) (hpos : ∀ n, 0 < b n) {c C ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) -
        (1 + c / ((c76_ratRootFloor a d n : ℕ) : ℝ))| ≤ C * ρ ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  have hspec := c79_ratRootFloor_spec a d ha had
  obtain ⟨B, hB⟩ := c79_ratRootFloor_plateau_and_sum_bound a d ha had
  exact c78_irrational_of_plateau_ratio_explosion b (c76_ratRootFloor a d) hpos
    (fun n => (hspec.1 n).1) hspec.2.2.2 hρ0 hρ1
    (c78_tendsto_mul_pow_zero_of_le_add_two (c76_ratRootFloor a d)
      (fun n => le_trans (hspec.1 n).2 (by omega)) hρ0 hρ1)
    happrox hB

private lemma c79_exists_gt_one_pow_mul_lt_one_clean (b : ℕ) {ρ : ℝ} (_hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ r : ℝ, 1 < r ∧ r ^ b * ρ < 1 := by
  have hcont : ContinuousAt (fun x : ℝ => x ^ b * ρ) 1 :=
    (continuous_pow b).continuousAt.mul continuousAt_const
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδpos, hδ⟩ := hcont (1 - ρ) (by linarith only [hρ1])
  refine ⟨1 + δ / 2, by linarith only [hδpos], ?_⟩
  have hdist : dist (1 + δ / 2) 1 < δ := by
    rw [Real.dist_eq]
    have hsub : (1 + δ / 2) - 1 = δ / 2 := by ring
    rw [hsub, abs_of_pos (by linarith only [hδpos])]
    linarith only [hδpos]
  have hval := hδ hdist
  rw [Real.dist_eq, one_pow, one_mul] at hval
  have hle := (abs_lt.1 hval).2
  linarith only [hle]

private lemma c79_poly_mul_pow_tendsto_zero (K : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ K * q ^ n) Filter.atTop (nhds 0) := by
  rcases eq_or_lt_of_le hq0 with rfl | hqpos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [zero_pow (by omega), mul_zero]
  · obtain ⟨r, hr1, hrq⟩ := c79_exists_gt_one_pow_mul_lt_one_clean K hqpos hq1
    have hε : 0 < r - 1 := by linarith only [hr1]
    have hlim : Filter.Tendsto (fun n : ℕ => (1 / (r - 1)) ^ K * (r ^ K * q) ^ n)
        Filter.atTop (nhds ((1 / (r - 1)) ^ K * 0)) :=
      tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hrq)
    rw [mul_zero] at hlim
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hlim
    have hbern : ∀ k : ℕ, 1 + (k : ℝ) * (r - 1) ≤ r ^ k := by
      intro k
      induction k with
      | zero => simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, le_refl]
      | succ j ih =>
        rw [pow_succ, Nat.cast_add, Nat.cast_one]
        have hmul : (1 + (j : ℝ) * (r - 1)) * r ≤ r ^ j * r :=
          mul_le_mul_of_nonneg_right ih (by linarith only [hr1])
        have hpos_j : 0 ≤ (j : ℝ) * (r - 1) * (r - 1) := by positivity
        nlinarith only [hmul, hpos_j]
    have hn_le : (n : ℝ) ≤ (1 / (r - 1)) * r ^ n := by
      have h1 : (n : ℝ) * (r - 1) ≤ r ^ n := by linarith only [hbern n]
      calc (n : ℝ) = ((n : ℝ) * (r - 1)) / (r - 1) := by field_simp [ne_of_gt hε]
        _ ≤ r ^ n / (r - 1) := div_le_div_of_nonneg_right h1 (le_of_lt hε)
        _ = (1 / (r - 1)) * r ^ n := by ring
    have hpow_le : (n : ℝ) ^ K ≤ (1 / (r - 1)) ^ K * (r ^ K) ^ n := by
      calc (n : ℝ) ^ K ≤ ((1 / (r - 1)) * r ^ n) ^ K :=
            pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le K
        _ = (1 / (r - 1)) ^ K * (r ^ n) ^ K := mul_pow _ _ K
        _ = (1 / (r - 1)) ^ K * (r ^ K) ^ n := by rw [← pow_mul, mul_comm n K, pow_mul]
    calc (n : ℝ) ^ K * q ^ n
        ≤ ((1 / (r - 1)) ^ K * (r ^ K) ^ n) * q ^ n :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
      _ = (1 / (r - 1)) ^ K * (r ^ K * q) ^ n := by rw [mul_assoc, ← mul_pow]

private lemma c80_y1_le_pow {a d m : ℕ} {y1 : ℝ}
    (hd : 2 ≤ d) (hm : 1 ≤ m) (_hy1_nonneg : 0 ≤ y1)
    (hy1_pow : y1 ^ d = ((m ^ d + 1 : ℕ) : ℝ) ^ a) :
    y1 ≤ (2 : ℝ) ^ a * (m : ℝ) ^ a := by
  have hd_pos : 0 < d := by omega
  have hle_pow : y1 ^ d ≤ ((2 : ℝ) ^ a * (m : ℝ) ^ a) ^ d := by
    rw [hy1_pow, ← mul_pow, ← pow_mul, mul_comm a d, pow_mul]
    gcongr
    have h1 : m ^ d + 1 ≤ (2 * m) ^ d := by
      have h2d : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hmd : 1 ≤ m ^ d := Nat.one_le_pow d m (by omega)
      rw [mul_pow]
      nlinarith
    have h1r : ((m ^ d + 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) ^ d := by exact_mod_cast h1
    simpa [Nat.cast_mul] using h1r
  exact le_of_pow_le_pow_left₀ hd_pos.ne' (by positivity) hle_pow

private lemma c80_ratio_sq_div_sub_bound {w0 w1 r0 r1 δ : ℝ}
    (hw0 : |w0| ≤ 2) (hr0 : |r0| ≤ 2)
    (hw1 : (1 / 2 : ℝ) ≤ w1) (hr1 : (1 / 2 : ℝ) ≤ r1)
    (h0 : |r0 - w0| ≤ δ) (h1 : |r1 - w1| ≤ δ) :
    |w0 ^ 2 / w1 - r0 ^ 2 / r1| ≤ 24 * δ := by
  have hw1_pos : (0 : ℝ) < w1 := by linarith
  have hr1_pos : (0 : ℝ) < r1 := by linarith
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) h0
  have hdiff : w0 ^ 2 / w1 - r0 ^ 2 / r1 =
      (w0 - r0) * (w0 + r0) / w1 + r0 ^ 2 * (r1 - w1) / (w1 * r1) := by
    field_simp
    ring
  rw [hdiff]
  have h1_term : |(w0 - r0) * (w0 + r0) / w1| ≤ 8 * δ := by
    rw [abs_div, abs_mul, abs_of_pos hw1_pos, div_le_iff₀ hw1_pos]
    have hsub : |w0 - r0| ≤ δ := by rwa [abs_sub_comm]
    have hadd : |w0 + r0| ≤ 4 := by
      calc |w0 + r0| ≤ |w0| + |r0| := abs_add_le w0 r0
        _ ≤ 2 + 2 := by linarith
        _ = 4 := by norm_num
    have hmul : |w0 - r0| * |w0 + r0| ≤ δ * 4 := by gcongr
    nlinarith
  have h2_term : |r0 ^ 2 * (r1 - w1) / (w1 * r1)| ≤ 16 * δ := by
    have hprod_pos : 0 < w1 * r1 := mul_pos hw1_pos hr1_pos
    rw [abs_div, abs_mul, abs_of_pos hprod_pos, div_le_iff₀ hprod_pos]
    have hr0_sq : |r0 ^ 2| ≤ 4 := by
      rw [abs_pow]
      nlinarith [abs_nonneg r0]
    have hmul : |r0 ^ 2| * |r1 - w1| ≤ 4 * δ := by gcongr
    have hwr : (1 / 4 : ℝ) ≤ w1 * r1 := by nlinarith
    nlinarith
  calc |(w0 - r0) * (w0 + r0) / w1 + r0 ^ 2 * (r1 - w1) / (w1 * r1)|
      ≤ |(w0 - r0) * (w0 + r0) / w1| + |r0 ^ 2 * (r1 - w1) / (w1 * r1)| := abs_add_le _ _
    _ ≤ 8 * δ + 16 * δ := add_le_add h1_term h2_term
    _ = 24 * δ := by ring

private lemma c81_liouville_diff_eq {a m s P0 P1 : ℕ} {r : ℤ} {y1 : ℝ}
    (hm : 1 ≤ m) (hs : 0 < s) (hP0 : 0 < P0) (hy1 : y1 ≠ 0) :
    let U : ℤ := ((s : ℤ) * ((m ^ a : ℕ) : ℤ) + r) ^ 2
    let V : ℤ := ((s : ℤ) * ((m ^ a : ℕ) : ℤ)) ^ 2
    let A : ℤ := (s : ℤ) * (U * (P0 : ℤ) - V * (P1 : ℤ))
    let B : ℤ := r * V * (P1 : ℤ)
    let w0 : ℝ := 1 + (r : ℝ) / ((s : ℝ) * ((m ^ a : ℕ) : ℝ))
    let w1 : ℝ := 1 + (r : ℝ) / ((s : ℝ) * y1)
    (A : ℝ) * y1 - (B : ℝ) =
      (s : ℝ) * (V : ℝ) * (P0 : ℝ) * y1 * (w0 ^ 2 - ((P1 : ℝ) / (P0 : ℝ)) * w1) := by
  intro U V A B w0 w1
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs)
  have hma0 : ((m ^ a : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero a (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hm)))
  have hP0' : (P0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hP0)
  dsimp only [A, B, U, V, w0, w1]
  push_cast
  field_simp [hs0, hma0, hP0', hy1]
  ring

private lemma c82_liouville_max_bound {a m s P0 P1 : ℕ} {r : ℤ}
    (hm : 1 ≤ m) (hs : 0 < s) (hP1 : P1 ≤ 9 * P0)
    (hw0 : |1 + (r : ℝ) / (s : ℝ) / ((m : ℝ) ^ a)| ≤ 2) :
    let U : ℤ := ((s : ℤ) * (m : ℤ) ^ a + r) ^ 2
    let V : ℤ := (s : ℤ) ^ 2 * (m : ℤ) ^ (2 * a)
    let A : ℤ := (s : ℤ) * (P0 : ℤ) * U - (s : ℤ) * (P1 : ℤ) * V
    let B : ℤ := r * (P1 : ℤ) * V
    max |(A : ℝ)| |(B : ℝ)| ≤
      (13 * (s : ℝ) + 9 * |(r : ℝ)|) * (s : ℝ) ^ 2 * (m : ℝ) ^ (2 * a) * (P0 : ℝ) := by
  intro U V A B
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hma_pos : (0 : ℝ) < (m : ℝ) ^ a := pow_pos hm_pos a
  have hP1_le : (P1 : ℝ) ≤ 9 * (P0 : ℝ) := by exact_mod_cast hP1
  have hV_eq : (V : ℝ) = (s : ℝ) ^ 2 * (m : ℝ) ^ (2 * a) := by
    dsimp only [V]; push_cast; ring
  have hV_nonneg : (0 : ℝ) ≤ (V : ℝ) := by rw [hV_eq]; positivity
  set w0 : ℝ := 1 + (r : ℝ) / (s : ℝ) / ((m : ℝ) ^ a)
  have hU_eq : (U : ℝ) = w0 ^ 2 * (V : ℝ) := by
    dsimp only [U, w0]
    rw [hV_eq, mul_comm 2 a, pow_mul]
    push_cast
    field_simp [hs_pos.ne', hma_pos.ne']
  have hw0_sq : w0 ^ 2 ≤ 4 := by
    nlinarith [abs_nonneg w0, sq_abs w0]
  have hU_le : (U : ℝ) ≤ 4 * (V : ℝ) := by
    rw [hU_eq]; nlinarith
  have hU_nonneg : (0 : ℝ) ≤ (U : ℝ) := by
    rw [hU_eq]; positivity
  have h_rhs : (13 * (s : ℝ) + 9 * |(r : ℝ)|) * (s : ℝ) ^ 2 * (m : ℝ) ^ (2 * a) * (P0 : ℝ) =
      (13 * (s : ℝ) + 9 * |(r : ℝ)|) * (V : ℝ) * (P0 : ℝ) := by
    rw [hV_eq]; ring
  rw [h_rhs]
  have hA : |(A : ℝ)| ≤ (13 * (s : ℝ) + 9 * |(r : ℝ)|) * (V : ℝ) * (P0 : ℝ) := by
    have hA_eq : (A : ℝ) = (s : ℝ) * (P0 : ℝ) * (U : ℝ) - (s : ℝ) * (P1 : ℝ) * (V : ℝ) := by
      dsimp only [A]; push_cast; ring
    rw [hA_eq]
    have h1 : |(s : ℝ) * (P0 : ℝ) * (U : ℝ) - (s : ℝ) * (P1 : ℝ) * (V : ℝ)| ≤
        |(s : ℝ) * (P0 : ℝ) * (U : ℝ)| + |(s : ℝ) * (P1 : ℝ) * (V : ℝ)| := abs_sub _ _
    have h2 : |(s : ℝ) * (P0 : ℝ) * (U : ℝ)| = (s : ℝ) * (P0 : ℝ) * (U : ℝ) :=
      abs_of_nonneg (by positivity)
    have h3 : |(s : ℝ) * (P1 : ℝ) * (V : ℝ)| = (s : ℝ) * (P1 : ℝ) * (V : ℝ) :=
      abs_of_nonneg (by positivity)
    have h4 : (s : ℝ) * (P0 : ℝ) * (U : ℝ) ≤ (s : ℝ) * (P0 : ℝ) * (4 * (V : ℝ)) := by gcongr
    have h5 : (s : ℝ) * (P1 : ℝ) * (V : ℝ) ≤ (s : ℝ) * (9 * (P0 : ℝ)) * (V : ℝ) := by gcongr
    have h6 : (0 : ℝ) ≤ 9 * |(r : ℝ)| * (V : ℝ) * (P0 : ℝ) := by positivity
    linarith
  have hB : |(B : ℝ)| ≤ (13 * (s : ℝ) + 9 * |(r : ℝ)|) * (V : ℝ) * (P0 : ℝ) := by
    have hB_eq : (B : ℝ) = (r : ℝ) * (P1 : ℝ) * (V : ℝ) := by
      dsimp only [B]; push_cast; ring
    rw [hB_eq, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (P1 : ℝ)),
      abs_of_nonneg hV_nonneg]
    have h1 : |(r : ℝ)| * (P1 : ℝ) * (V : ℝ) ≤ |(r : ℝ)| * (9 * (P0 : ℝ)) * (V : ℝ) := by gcongr
    have h2 : (0 : ℝ) ≤ 13 * (s : ℝ) * (V : ℝ) * (P0 : ℝ) := by positivity
    linarith
  exact max_le hA hB

private lemma c82_liouville_diff_bound {a d m s P0 P1 : ℕ} {r : ℤ} {y1 r0 r1 δ η : ℝ}
    (hd : 2 ≤ d) (hm : 1 ≤ m) (hs : 0 < s) (hP0 : 0 < P0)
    (hy1_pos : 0 < y1) (hy1_pow : y1 ^ d = ((m ^ d + 1 : ℕ) : ℝ) ^ a)
    (hw0 : |1 + (r : ℝ) / ((s : ℝ) * ((m ^ a : ℕ) : ℝ))| ≤ 2)
    (hr0 : |r0| ≤ 2)
    (hw1_lo : (1 / 2 : ℝ) ≤ 1 + (r : ℝ) / ((s : ℝ) * y1))
    (hw1_hi : 1 + (r : ℝ) / ((s : ℝ) * y1) ≤ 2)
    (hr1_lo : (1 / 2 : ℝ) ≤ r1)
    (h0 : |r0 - (1 + (r : ℝ) / ((s : ℝ) * ((m ^ a : ℕ) : ℝ)))| ≤ δ)
    (h1 : |r1 - (1 + (r : ℝ) / ((s : ℝ) * y1))| ≤ δ)
    (hη : |r0 ^ 2 / r1 - (P1 : ℝ) / (P0 : ℝ)| ≤ η) :
    let U : ℤ := ((s : ℤ) * ((m ^ a : ℕ) : ℤ) + r) ^ 2
    let V : ℤ := ((s : ℤ) * ((m ^ a : ℕ) : ℤ)) ^ 2
    let A : ℤ := (s : ℤ) * (U * (P0 : ℤ) - V * (P1 : ℤ))
    let B : ℤ := r * V * (P1 : ℤ)
    |(A : ℝ) * y1 - (B : ℝ)| ≤
      2 * (2 : ℝ) ^ a * (s : ℝ) ^ 3 * (m : ℝ) ^ (3 * a) * (P0 : ℝ) * (24 * δ + η) := by
  intro U V A B
  set w0 : ℝ := 1 + (r : ℝ) / ((s : ℝ) * ((m ^ a : ℕ) : ℝ))
  set w1 : ℝ := 1 + (r : ℝ) / ((s : ℝ) * y1)
  have hdiff := c81_liouville_diff_eq (a := a) (m := m) (s := s) (P0 := P0) (P1 := P1)
    (r := r) (y1 := y1) hm hs hP0 hy1_pos.ne'
  dsimp only at hdiff
  have hw1_pos : 0 < w1 := by linarith
  have hfac : w0 ^ 2 - (P1 : ℝ) / (P0 : ℝ) * w1 = w1 * (w0 ^ 2 / w1 - (P1 : ℝ) / (P0 : ℝ)) := by
    field_simp [hw1_pos.ne']
  have hrat : |w0 ^ 2 / w1 - r0 ^ 2 / r1| ≤ 24 * δ :=
    c80_ratio_sq_div_sub_bound hw0 hr0 hw1_lo hr1_lo h0 h1
  have herr : |w0 ^ 2 / w1 - (P1 : ℝ) / (P0 : ℝ)| ≤ 24 * δ + η := by
    have htri : |w0 ^ 2 / w1 - (P1 : ℝ) / (P0 : ℝ)| ≤
        |w0 ^ 2 / w1 - r0 ^ 2 / r1| + |r0 ^ 2 / r1 - (P1 : ℝ) / (P0 : ℝ)| :=
      abs_sub_le (w0 ^ 2 / w1) (r0 ^ 2 / r1) ((P1 : ℝ) / (P0 : ℝ))
    linarith
  have hy1_le : y1 ≤ (2 : ℝ) ^ a * (m : ℝ) ^ a :=
    c80_y1_le_pow hd hm hy1_pos.le hy1_pow
  have hV_eq : (V : ℝ) = (s : ℝ) ^ 2 * (m : ℝ) ^ (2 * a) := by
    dsimp only [V]; push_cast; rw [mul_comm 2 a, pow_mul]; ring
  have hV_nonneg : (0 : ℝ) ≤ (V : ℝ) := by rw [hV_eq]; positivity
  rw [hdiff, hfac, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul]
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (s : ℝ)),
      abs_of_nonneg hV_nonneg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (P0 : ℝ)),
      abs_of_nonneg hy1_pos.le,
      abs_of_nonneg hw1_pos.le]
  have hstep1 :
      (s : ℝ) * (V : ℝ) * (P0 : ℝ) * y1 * w1 * |w0 ^ 2 / w1 - (P1 : ℝ) / (P0 : ℝ)| ≤
      (s : ℝ) * (V : ℝ) * (P0 : ℝ) * ((2 : ℝ) ^ a * (m : ℝ) ^ a) * 2 * (24 * δ + η) := by
    have h1 : 0 ≤ 24 * δ + η := le_trans (abs_nonneg _) herr
    gcongr
  have hpow : (m : ℝ) ^ (2 * a) * (m : ℝ) ^ a = (m : ℝ) ^ (3 * a) := by
    rw [← pow_add]; congr 1; omega
  calc
    (s : ℝ) * (V : ℝ) * (P0 : ℝ) * y1 * (w1 * |w0 ^ 2 / w1 - (P1 : ℝ) / (P0 : ℝ)|)
        = (s : ℝ) * (V : ℝ) * (P0 : ℝ) * y1 * w1 * |w0 ^ 2 / w1 - (P1 : ℝ) / (P0 : ℝ)| := by ring
    _ ≤ (s : ℝ) * (V : ℝ) * (P0 : ℝ) * ((2 : ℝ) ^ a * (m : ℝ) ^ a) * 2 * (24 * δ + η) := hstep1
    _ = 2 * (2 : ℝ) ^ a * (s : ℝ) ^ 3 * ((m : ℝ) ^ (2 * a) * (m : ℝ) ^ a) * (P0 : ℝ) * (24 * δ + η) := by
          rw [hV_eq]; ring
    _ = 2 * (2 : ℝ) ^ a * (s : ℝ) ^ 3 * (m : ℝ) ^ (3 * a) * (P0 : ℝ) * (24 * δ + η) := by
          rw [hpow]

private lemma c82_liouville_step_ineq {a d m s P0 P1 : ℕ} {r : ℤ} {y1 r0 r1 δ η : ℝ}
    (hd : 2 ≤ d) (hcop : Nat.Coprime a d) (hm : 1 ≤ m)
    (hs : 0 < s) (hr : r ≠ 0) (hP0 : 0 < P0) (hP1_pos : 0 < P1) (hP1_le : P1 ≤ 9 * P0)
    (hy1_pos : 0 < y1) (hy1_pow : y1 ^ d = ((m ^ d + 1 : ℕ) : ℝ) ^ a)
    (hw0 : |1 + (r : ℝ) / ((s : ℝ) * ((m ^ a : ℕ) : ℝ))| ≤ 2)
    (hr0 : |r0| ≤ 2)
    (hw1_lo : (1 / 2 : ℝ) ≤ 1 + (r : ℝ) / ((s : ℝ) * y1))
    (hw1_hi : 1 + (r : ℝ) / ((s : ℝ) * y1) ≤ 2)
    (hr1_lo : (1 / 2 : ℝ) ≤ r1)
    (h0 : |r0 - (1 + (r : ℝ) / ((s : ℝ) * ((m ^ a : ℕ) : ℝ)))| ≤ δ)
    (h1 : |r1 - (1 + (r : ℝ) / ((s : ℝ) * y1))| ≤ δ)
    (hη : |r0 ^ 2 / r1 - (P1 : ℝ) / (P0 : ℝ)| ≤ η) :
    (1 : ℝ) ≤
      (d : ℝ) * ((2 : ℝ) ^ a * (13 * (s : ℝ) + 9 * |(r : ℝ)|) * (s : ℝ) ^ 2) ^ (d - 1) *
        (2 * (2 : ℝ) ^ a * (s : ℝ) ^ 3) * (m : ℝ) ^ (3 * a * d) * (P0 : ℝ) ^ d * (24 * δ + η) := by
  have h74 := c74_liouville_int_nonzero_and_bound (P0 := P0) hd hcop hm hs hr hP1_pos hy1_pow
  dsimp only at h74
  set U : ℤ := ((s : ℤ) * ((m ^ a : ℕ) : ℤ) + r) ^ 2
  set V : ℤ := ((s : ℤ) * ((m ^ a : ℕ) : ℤ)) ^ 2
  set A : ℤ := (s : ℤ) * (U * (P0 : ℤ) - V * (P1 : ℤ))
  set B : ℤ := r * V * (P1 : ℤ)
  have hI_ge1 : (1 : ℝ) ≤ |(A : ℝ) ^ d * (((m ^ d + 1 : ℕ) : ℝ) ^ a) - (B : ℝ) ^ d| := by
    have h1z : (1 : ℤ) ≤ |A ^ d * ((m ^ d + 1 : ℕ) : ℤ) ^ a - B ^ d| := Int.one_le_abs h74.1
    have h1r : (1 : ℝ) ≤ ((|A ^ d * ((m ^ d + 1 : ℕ) : ℤ) ^ a - B ^ d| : ℤ) : ℝ) := by
      exact_mod_cast h1z
    simpa [Int.cast_abs] using h1r
  have hw0' : |1 + (r : ℝ) / (s : ℝ) / ((m : ℝ) ^ a)| ≤ 2 := by
    simpa [div_div, Nat.cast_pow] using hw0
  have hmax_raw := c82_liouville_max_bound (a := a) (m := m) (s := s) (P0 := P0) (P1 := P1)
    (r := r) hm hs hP1_le hw0'
  dsimp only at hmax_raw
  have hA_eq : A = (s : ℤ) * (P0 : ℤ) * ((s : ℤ) * (m : ℤ) ^ a + r) ^ 2 -
      (s : ℤ) * (P1 : ℤ) * ((s : ℤ) ^ 2 * (m : ℤ) ^ (2 * a)) := by
    dsimp only [A, U, V]; push_cast; rw [mul_comm 2 a, pow_mul]; ring
  have hB_eq : B = r * (P1 : ℤ) * ((s : ℤ) ^ 2 * (m : ℤ) ^ (2 * a)) := by
    dsimp only [B, V]; push_cast; rw [mul_comm 2 a, pow_mul]; ring
  rw [← hA_eq, ← hB_eq] at hmax_raw
  set M : ℝ := (13 * (s : ℝ) + 9 * |(r : ℝ)|) * (s : ℝ) ^ 2 * (m : ℝ) ^ (2 * a) * (P0 : ℝ)
  have hA_le : |(A : ℝ)| ≤ M := le_trans (le_max_left _ _) hmax_raw
  have hB_le : |(B : ℝ)| ≤ M := le_trans (le_max_right _ _) hmax_raw
  have hM_nonneg : 0 ≤ M := by positivity
  have hy1_le : y1 ≤ (2 : ℝ) ^ a * (m : ℝ) ^ a := c80_y1_le_pow hd hm hy1_pos.le hy1_pow
  have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ a * (m : ℝ) ^ a := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ a := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (m : ℝ) ^ a := one_le_pow₀ (by exact_mod_cast hm)
    nlinarith
  have hmax_Ay1_B : max |(A : ℝ) * y1| |(B : ℝ)| ≤
      ((2 : ℝ) ^ a * (13 * (s : ℝ) + 9 * |(r : ℝ)|) * (s : ℝ) ^ 2) * (m : ℝ) ^ (3 * a) * (P0 : ℝ) := by
    have hpow : (m : ℝ) ^ (2 * a) * (m : ℝ) ^ a = (m : ℝ) ^ (3 * a) := by
      rw [← pow_add]; congr 1; omega
    have hRHS : M * ((2 : ℝ) ^ a * (m : ℝ) ^ a) =
        ((2 : ℝ) ^ a * (13 * (s : ℝ) + 9 * |(r : ℝ)|) * (s : ℝ) ^ 2) * (m : ℝ) ^ (3 * a) * (P0 : ℝ) := by
      dsimp only [M]; rw [← hpow]; ring
    rw [← hRHS]
    refine max_le ?_ ?_
    · rw [abs_mul, abs_of_nonneg hy1_pos.le]
      exact mul_le_mul hA_le hy1_le hy1_pos.le hM_nonneg
    · calc |(B : ℝ)| ≤ M := hB_le
        _ = M * 1 := (mul_one M).symm
        _ ≤ M * ((2 : ℝ) ^ a * (m : ℝ) ^ a) := mul_le_mul_of_nonneg_left h2m_ge1 hM_nonneg
  have hdiff := c82_liouville_diff_bound hd hm hs hP0 hy1_pos hy1_pow hw0 hr0 hw1_lo hw1_hi hr1_lo h0 h1 hη
  dsimp only at hdiff
  have hstep :
      (d : ℝ) * (max |(A : ℝ) * y1| |(B : ℝ)|) ^ (d - 1) * |(A : ℝ) * y1 - (B : ℝ)| ≤
      (d : ℝ) * (((2 : ℝ) ^ a * (13 * (s : ℝ) + 9 * |(r : ℝ)|) * (s : ℝ) ^ 2) *
        (m : ℝ) ^ (3 * a) * (P0 : ℝ)) ^ (d - 1) *
        (2 * (2 : ℝ) ^ a * (s : ℝ) ^ 3 * (m : ℝ) ^ (3 * a) * (P0 : ℝ) * (24 * δ + η)) := by
    have hmax_nn : 0 ≤ max |(A : ℝ) * y1| |(B : ℝ)| := le_trans (abs_nonneg _) (le_max_left _ _)
    gcongr
  have hpow_m : ((m : ℝ) ^ (3 * a)) ^ (d - 1) * (m : ℝ) ^ (3 * a) = (m : ℝ) ^ (3 * a * d) := by
    rw [← pow_mul, ← pow_add]; congr 1
    have : d - 1 + 1 = d := by omega
    calc 3 * a * (d - 1) + 3 * a = 3 * a * (d - 1 + 1) := by ring
      _ = 3 * a * d := by rw [this]
  have hpow_P : (P0 : ℝ) ^ (d - 1) * (P0 : ℝ) = (P0 : ℝ) ^ d := by
    rw [← pow_succ]; congr 1; omega
  calc
    (1 : ℝ) ≤ |(A : ℝ) ^ d * (((m ^ d + 1 : ℕ) : ℝ) ^ a) - (B : ℝ) ^ d| := hI_ge1
    _ ≤ (d : ℝ) * (max |(A : ℝ) * y1| |(B : ℝ)|) ^ (d - 1) * |(A : ℝ) * y1 - (B : ℝ)| := h74.2
    _ ≤ (d : ℝ) * (((2 : ℝ) ^ a * (13 * (s : ℝ) + 9 * |(r : ℝ)|) * (s : ℝ) ^ 2) *
          (m : ℝ) ^ (3 * a) * (P0 : ℝ)) ^ (d - 1) *
          (2 * (2 : ℝ) ^ a * (s : ℝ) ^ 3 * (m : ℝ) ^ (3 * a) * (P0 : ℝ) * (24 * δ + η)) := hstep
    _ = (d : ℝ) * ((2 : ℝ) ^ a * (13 * (s : ℝ) + 9 * |(r : ℝ)|) * (s : ℝ) ^ 2) ^ (d - 1) *
          (2 * (2 : ℝ) ^ a * (s : ℝ) ^ 3) *
          (((m : ℝ) ^ (3 * a)) ^ (d - 1) * (m : ℝ) ^ (3 * a)) *
          ((P0 : ℝ) ^ (d - 1) * (P0 : ℝ)) * (24 * δ + η) := by
          rw [mul_pow, mul_pow]; ring
    _ = (d : ℝ) * ((2 : ℝ) ^ a * (13 * (s : ℝ) + 9 * |(r : ℝ)|) * (s : ℝ) ^ 2) ^ (d - 1) *
          (2 * (2 : ℝ) ^ a * (s : ℝ) ^ 3) * (m : ℝ) ^ (3 * a * d) * (P0 : ℝ) ^ d * (24 * δ + η) := by
          rw [hpow_m, hpow_P]

private lemma c82_pow_root_tendsto_atTop {a d : ℕ} (ha : 1 ≤ a) (hd : 2 ≤ d)
    (y : ℕ → ℝ) (hy_pos : ∀ n, 0 < y n)
    (hy_pow : ∀ n, (y n) ^ d = ((n + 1 : ℕ) : ℝ) ^ a) :
    Filter.Tendsto y Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  set M : ℝ := max B 1
  have hM1 : 1 ≤ M := le_max_right B 1
  have hM0 : 0 ≤ M := by linarith
  refine ⟨Nat.ceil (M ^ d), fun n hn => ?_⟩
  have h1 : M ^ d ≤ ((n + 1 : ℕ) : ℝ) := by
    have hceil : M ^ d ≤ (Nat.ceil (M ^ d) : ℝ) := Nat.le_ceil _
    have hn' : (Nat.ceil (M ^ d) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast
    linarith
  have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ a := by
    have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    calc ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ ((n + 1 : ℕ) : ℝ) ^ a := pow_le_pow_right₀ hge1 ha
  have h3 : M ^ d ≤ (y n) ^ d := by rw [hy_pow n]; linarith
  have h4 : M ≤ y n := le_of_pow_le_pow_left₀ (by omega : d ≠ 0) (hy_pos n).le h3
  exact le_trans (le_max_left B 1) h4

private lemma c82_smooth_pow_ratio_tendsto_one (b : ℕ → ℕ) (y : ℕ → ℝ)
    (hy_top : Filter.Tendsto y Filter.atTop Filter.atTop)
    {c C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - (1 + c / y n)| ≤ C * ρ ^ n) :
    Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1) := by
  have hdiv : Filter.Tendsto (fun n => c / y n) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hy_top
  have hw : Filter.Tendsto (fun n => 1 + c / y n) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hdiv
  have herr : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - (1 + c / y n))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using happrox n) ?_
    have hpow : Filter.Tendsto (fun n : ℕ => ρ ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1
    simpa using (tendsto_const_nhds (x := C)).mul hpow
  have hsum := herr.add hw
  simpa using hsum

private lemma c83_smooth_pow_eventually_contra
    {a d s : ℕ} (hd : 2 ≤ d) (hcop : Nat.Coprime a d) (hs : 0 < s)
    {r : ℤ} (hr : r ≠ 0)
    (y R : ℕ → ℝ) (P : ℕ → ℕ)
    (hy_pos : ∀ n, 0 < y n)
    (hy_pow : ∀ n, (y n) ^ d = ((n + 1 : ℕ) : ℝ) ^ a)
    {C C_P C_η q r0 : ℝ} (hC0 : 0 ≤ C) (_hCP0 : 0 ≤ C_P) (hCη0 : 0 ≤ C_η)
    (hq0 : 0 < q) (hr0_pos : 0 < r0) (hbase : r0 ^ d * q < 1)
    (h_ev : ∀ᶠ n in Filter.atTop,
      0 < P n ∧ 0 < P (n + 1) ∧ P (n + 1) ≤ 9 * P n ∧
      (P n : ℝ) ≤ C_P * r0 ^ n ∧
      |1 + (r : ℝ) / ((s : ℝ) * y n)| ≤ 2 ∧
      |R n| ≤ 2 ∧
      (1 / 2 : ℝ) ≤ 1 + (r : ℝ) / ((s : ℝ) * y (n + 1)) ∧
      1 + (r : ℝ) / ((s : ℝ) * y (n + 1)) ≤ 2 ∧
      (1 / 2 : ℝ) ≤ R (n + 1) ∧
      |R n - (1 + (r : ℝ) / ((s : ℝ) * y n))| ≤ C * q ^ n ∧
      |R (n + 1) - (1 + (r : ℝ) / ((s : ℝ) * y (n + 1)))| ≤ C * q ^ n ∧
      |R n ^ 2 / R (n + 1) - (P (n + 1) : ℝ) / (P n : ℝ)| ≤ C_η * q ^ n) :
    False := by
  set base : ℝ := r0 ^ d * q
  have hbase_pos : 0 < base := by positivity
  set A_c : ℝ := (d : ℝ) * ((2 : ℝ) ^ a * (13 * (s : ℝ) + 9 * |(r : ℝ)|) * (s : ℝ) ^ 2) ^ (d - 1) *
      (2 * (2 : ℝ) ^ a * (s : ℝ) ^ 3)
  set K_c : ℝ := A_c * C_P ^ d * (24 * C + C_η)
  have hA_nonneg : 0 ≤ A_c := by positivity
  have h_tend0 : Filter.Tendsto (fun k : ℕ => (k : ℝ) ^ (3 * a) * base ^ k)
      Filter.atTop (nhds 0) :=
    c79_poly_mul_pow_tendsto_zero (3 * a) (le_of_lt hbase_pos) hbase
  have h_tend1 : Filter.Tendsto
      (fun n : ℕ => (K_c / base) * (((n + 1 : ℕ) : ℝ) ^ (3 * a) * base ^ (n + 1)))
      Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (h_tend0.comp (Filter.tendsto_add_atTop_nat 1)).const_mul (K_c / base)
  have h_lt1 : ∀ᶠ n in Filter.atTop, K_c * ((n + 1 : ℕ) : ℝ) ^ (3 * a) * base ^ n < 1 := by
    filter_upwards [h_tend1.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    have heq : K_c * ((n + 1 : ℕ) : ℝ) ^ (3 * a) * base ^ n =
        (K_c / base) * (((n + 1 : ℕ) : ℝ) ^ (3 * a) * base ^ (n + 1)) := by
      rw [pow_succ]; field_simp [ne_of_gt hbase_pos]
    linarith
  rcases Filter.eventually_atTop.mp (h_ev.and h_lt1) with ⟨N, hN⟩
  set m : ℕ := N + 1
  have hm1 : 1 ≤ m := by omega
  have hmd_ge : m ≤ m ^ d := Nat.le_self_pow (by omega) m
  set n : ℕ := m ^ d - 1
  have hn_ge : N ≤ n := by omega
  have hn1 : n + 1 = m ^ d := by omega
  have hn2 : n + 1 + 1 = m ^ d + 1 := by omega
  rcases hN n hn_ge with ⟨⟨hP0, hP1, hP1_le, hP_bd, hw0, hr0, hw1_lo, hw1_hi, hr1_lo, h0, h1, hη⟩, h_small⟩
  have hyn : y n = ((m ^ a : ℕ) : ℝ) := by
    have hpow : (y n) ^ d = (((m ^ a : ℕ) : ℝ)) ^ d := by
      rw [hy_pow n, hn1]; push_cast; ring
    exact (pow_left_inj₀ (le_of_lt (hy_pos n)) (by positivity) (by omega)).mp hpow
  have hy1_pow : (y (n + 1)) ^ d = ((m ^ d + 1 : ℕ) : ℝ) ^ a := by
    rw [hy_pow (n + 1), hn2]
  rw [hyn] at hw0 h0
  have hstep := c82_liouville_step_ineq hd hcop hm1 hs hr hP0 hP1 hP1_le
    (hy_pos (n + 1)) hy1_pow hw0 hr0 hw1_lo hw1_hi hr1_lo h0 h1 hη
  change (1 : ℝ) ≤ A_c * (m : ℝ) ^ (3 * a * d) * (P n : ℝ) ^ d *
      (24 * (C * q ^ n) + C_η * q ^ n) at hstep
  have hPn_pow : (P n : ℝ) ^ d ≤ C_P ^ d * (r0 ^ d) ^ n := by
    calc (P n : ℝ) ^ d ≤ (C_P * r0 ^ n) ^ d := by gcongr
      _ = C_P ^ d * (r0 ^ d) ^ n := by rw [mul_pow, ← pow_mul, mul_comm n d, pow_mul]
  have hm_pow : (m : ℝ) ^ (3 * a * d) = ((n + 1 : ℕ) : ℝ) ^ (3 * a) := by
    rw [hn1]; push_cast; rw [← pow_mul, mul_comm d (3 * a)]
  have hbound : A_c * (m : ℝ) ^ (3 * a * d) * (P n : ℝ) ^ d * (24 * (C * q ^ n) + C_η * q ^ n) ≤
      K_c * ((n + 1 : ℕ) : ℝ) ^ (3 * a) * base ^ n := by
    have hfac : 24 * (C * q ^ n) + C_η * q ^ n = (24 * C + C_η) * q ^ n := by ring
    rw [hfac, hm_pow]
    have hmul : A_c * ((n + 1 : ℕ) : ℝ) ^ (3 * a) * (P n : ℝ) ^ d * ((24 * C + C_η) * q ^ n) ≤
        A_c * ((n + 1 : ℕ) : ℝ) ^ (3 * a) * (C_P ^ d * (r0 ^ d) ^ n) * ((24 * C + C_η) * q ^ n) := by
      gcongr
    have hrhs : A_c * ((n + 1 : ℕ) : ℝ) ^ (3 * a) * (C_P ^ d * (r0 ^ d) ^ n) * ((24 * C + C_η) * q ^ n) =
        K_c * ((n + 1 : ℕ) : ℝ) ^ (3 * a) * base ^ n := by
      dsimp only [K_c, base]; rw [mul_pow]; ring
    linarith
  linarith

private lemma c84_eventually_mem_Icc_half_two {f : ℕ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds 1)) :
    ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) ≤ f n ∧ f n ≤ 2 := by
  have hmem : Set.Ioo (1 / 2 : ℝ) 2 ∈ nhds (1 : ℝ) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  filter_upwards [hf.eventually hmem] with n hn
  exact ⟨le_of_lt hn.1, le_of_lt hn.2⟩

private lemma c84_ratio_sq_div_eq (b : ℕ → ℕ) (n : ℕ) :
    ((b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) ^ 2 / ((b (n + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (n + 1))) =
      (b n : ℝ) ^ 2 / (b (n + 1) : ℝ) := by
  have h2n : ((2 : ℝ) ^ (2 ^ n)) ^ 2 = (2 : ℝ) ^ (2 ^ (n + 1)) := by
    rw [← pow_mul, pow_succ]
  have hpos : (2 : ℝ) ^ (2 ^ (n + 1)) ≠ 0 := by positivity
  rw [div_pow, h2n, div_div_div_cancel_right₀ hpos]

private theorem c84_irrational_of_smooth_rat_pow_perturbation (b : ℕ → ℕ)
    {a d s : ℕ} (ha : 1 ≤ a) (hd : 2 ≤ d) (hcop : Nat.Coprime a d) (hs : 0 < s)
    {r : ℤ} (hr : r ≠ 0) (hpos : ∀ n, 0 < b n)
    (y : ℕ → ℝ) (hy_pos : ∀ n, 0 < y n)
    (hy_pow : ∀ n, (y n) ^ d = ((n + 1 : ℕ) : ℝ) ^ a)
    {C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - (1 + ((r : ℝ) / (s : ℝ)) / y n)| ≤ C * ρ ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  have hC0 : 0 ≤ C := by
    have h0 := happrox 0
    simp only [pow_zero, mul_one] at h0
    exact le_trans (abs_nonneg _) h0
  have hy_top : Filter.Tendsto y Filter.atTop Filter.atTop :=
    c82_pow_root_tendsto_atTop ha hd y hy_pos hy_pow
  have hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1) :=
    c82_smooth_pow_ratio_tendsto_one b y hy_top hρ0 hρ1 happrox
  by_contra hrat
  obtain ⟨u, v, hu, hv, _, hsum, hlt, hu_step, hv_step, hrig⟩ :=
    c69_rat_sum_ratio_rigidity_bounds b hpos hlim hrat
  obtain ⟨r0, hr0_gt1, hbase⟩ := c79_exists_gt_one_pow_mul_lt_one_clean d hρ0 hρ1
  have hr0_pos : 0 < r0 := by linarith
  have hP_le := c22_P_le_r_pow b u v hpos hlim hu hv hsum hlt hu_step hv_step r0 hr0_gt1
  have hPratio := c5_P_ratio_tendsto_one b u v hpos hlim hu hv hsum hlt hu_step hv_step
  have hP_step : ∀ᶠ n in Filter.atTop, c5_P b u v (n + 1) ≤ 9 * c5_P b u v n := by
    filter_upwards [c84_eventually_mem_Icc_half_two hPratio] with n hn
    have hPn1 : (0 : ℝ) < (c5_P b u v (n + 1) : ℝ) := by exact_mod_cast c5_P_pos b u v hpos hu hv (n + 1)
    have hle : (1 / 2 : ℝ) * (c5_P b u v (n + 1) : ℝ) ≤ (c5_P b u v n : ℝ) := (le_div_iff₀ hPn1).mp hn.1
    have hle9 : (c5_P b u v (n + 1) : ℝ) ≤ ((9 * c5_P b u v n : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hle9
  have hw_lim : Filter.Tendsto (fun n => 1 + (r : ℝ) / ((s : ℝ) * y n)) Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun n => (y n)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hy_top
    have hterm : Filter.Tendsto (fun n => ((r : ℝ) / (s : ℝ)) * (y n)⁻¹) Filter.atTop (nhds 0) := by
      simpa using hinv.const_mul ((r : ℝ) / (s : ℝ))
    have h1 : Filter.Tendsto (fun n => 1 + ((r : ℝ) / (s : ℝ)) * (y n)⁻¹) Filter.atTop (nhds 1) := by
      simpa using hterm.const_add (1 : ℝ)
    refine h1.congr fun n => ?_
    rw [div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv]
  have hw_ev := c84_eventually_mem_Icc_half_two hw_lim
  have hw_ev1 := (Filter.tendsto_add_atTop_nat 1).eventually hw_ev
  have hR_ev := c84_eventually_mem_Icc_half_two hlim
  have hR_ev1 := (Filter.tendsto_add_atTop_nat 1).eventually hR_ev
  have h2pow := c69_two_mul_inv_two_pow_two_pow_le_pow hρ0
  have h_ev : ∀ᶠ n in Filter.atTop,
      0 < c5_P b u v n ∧ 0 < c5_P b u v (n + 1) ∧ c5_P b u v (n + 1) ≤ 9 * c5_P b u v n ∧
      (c5_P b u v n : ℝ) ≤ 1 * r0 ^ n ∧
      |1 + (r : ℝ) / ((s : ℝ) * y n)| ≤ 2 ∧
      |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n)| ≤ 2 ∧
      (1 / 2 : ℝ) ≤ 1 + (r : ℝ) / ((s : ℝ) * y (n + 1)) ∧
      1 + (r : ℝ) / ((s : ℝ) * y (n + 1)) ≤ 2 ∧
      (1 / 2 : ℝ) ≤ (b (n + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (n + 1)) ∧
      |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - (1 + (r : ℝ) / ((s : ℝ) * y n))| ≤ C * ρ ^ n ∧
      |(b (n + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (n + 1)) - (1 + (r : ℝ) / ((s : ℝ) * y (n + 1)))| ≤ C * ρ ^ n ∧
      |((b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) ^ 2 / ((b (n + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (n + 1))) -
        (c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ)| ≤ 1 * ρ ^ n := by
    filter_upwards [hP_le, hP_step, hw_ev, hw_ev1, hR_ev, hR_ev1, hrig, h2pow]
      with n hPn_le hPn_step hwn hwn1 hRn hRn1 hrign h2n
    have happ0 : |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - (1 + (r : ℝ) / ((s : ℝ) * y n))| ≤ C * ρ ^ n := by
      simpa [div_div] using happrox n
    have happ1 : |(b (n + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (n + 1)) - (1 + (r : ℝ) / ((s : ℝ) * y (n + 1)))| ≤ C * ρ ^ n := by
      have h1 : |(b (n + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (n + 1)) - (1 + (r : ℝ) / ((s : ℝ) * y (n + 1)))| ≤ C * ρ ^ (n + 1) := by
        simpa [div_div] using happrox (n + 1)
      have hpow_le : ρ ^ (n + 1) ≤ ρ ^ n := by
        rw [pow_succ]
        nlinarith [pow_nonneg (le_of_lt hρ0) n]
      exact le_trans h1 (mul_le_mul_of_nonneg_left hpow_le hC0)
    have hdiff_le : |((b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) ^ 2 / ((b (n + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (n + 1))) -
        (c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ)| ≤ 1 * ρ ^ n := by
      rw [c84_ratio_sq_div_eq, one_mul]
      have hpos_lo : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((2 : ℝ) ^ (2 ^ n))⁻¹ := by positivity
      rw [abs_of_nonneg (le_trans hpos_lo hrign.1)]
      exact le_trans hrign.2 h2n
    refine ⟨c5_P_pos b u v hpos hu hv n, c5_P_pos b u v hpos hu hv (n + 1), hPn_step,
      by simpa using hPn_le,
      abs_le.mpr ⟨by linarith [hwn.1], hwn.2⟩,
      abs_le.mpr ⟨by linarith [hRn.1], hRn.2⟩,
      hwn1.1, hwn1.2, hRn1.1, happ0, happ1, hdiff_le⟩
  exact c83_smooth_pow_eventually_contra hd hcop hs hr y (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n))
    (c5_P b u v) hy_pos hy_pow hC0 (by norm_num) (by norm_num) hρ0 hr0_pos hbase h_ev

private theorem c84_irrational_of_real_sqrt_perturbation_rat (b : ℕ → ℕ)
    {s : ℕ} (hs : 0 < s) {r : ℤ} (hr : r ≠ 0) (hpos : ∀ n, 0 < b n)
    {C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) -
      (1 + ((r : ℝ) / (s : ℝ)) / Real.sqrt ((n + 1 : ℕ) : ℝ))| ≤ C * ρ ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  refine c84_irrational_of_smooth_rat_pow_perturbation b (a := 1) (d := 2) (s := s)
    (by decide) (by decide) (by decide) hs hr hpos
    (fun n => Real.sqrt ((n + 1 : ℕ) : ℝ))
    (fun n => Real.sqrt_pos.mpr (by positivity))
    (fun n => by rw [pow_one, Real.sq_sqrt (by positivity)])
    hρ0 hρ1 happrox

private theorem c84_irrational_of_doubling_plateau_all_real (b m : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n) (hm_pos : ∀ n, 0 < m n)
    (hm_le : ∀ n, m n ≤ n + 2)
    (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    {c C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - (1 + c / (m n : ℝ))| ≤ C * ρ ^ n)
    (hdbl : ∀ N : ℕ, ∃ n0 ≥ N, 1 ≤ n0 ∧ ∀ j ≤ n0, m (n0 + j) = m n0) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  refine c78_irrational_of_plateau_ratio_explosion b m hpos hm_pos hm_top (B := 1)
    hρ0 hρ1 (c78_tendsto_mul_pow_zero_of_le_add_two m hm_le hρ0 hρ1) happrox ?_
  intro N
  obtain ⟨n0, hn0_ge, hn0_pos, hconst⟩ := hdbl N
  refine ⟨n0, hn0_ge, n0, hn0_pos, hconst, ?_⟩
  rw [one_mul]
  calc ∑ k ∈ Finset.range n0, (1 : ℝ) / (m k : ℝ)
      ≤ ∑ _k ∈ Finset.range n0, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hmk : (1 : ℝ) ≤ (m k : ℝ) := by exact_mod_cast hm_pos k
        exact div_le_one_of_le₀ hmk (by positivity)
    _ = (n0 : ℝ) := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma c84_log_log_const_on_doubling (k : ℕ) (hk : 3 ≤ k) :
    let n0 := 2 ^ (2 ^ k) - 4
    1 ≤ n0 ∧ ∀ j ≤ n0, Nat.log 2 (Nat.log 2 (n0 + j + 4)) = k := by
  intro n0
  have h2k_ge : 8 ≤ 2 ^ k := by
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega
  have h22k_ge : 256 ≤ 2 ^ (2 ^ k) := by
    have : 2 ^ 8 ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by decide) h2k_ge
    omega
  have hn0_pos : 1 ≤ n0 := by dsimp only [n0]; omega
  refine ⟨hn0_pos, fun j hj => ?_⟩
  have hsum_lo : 2 ^ (2 ^ k) ≤ n0 + j + 4 := by dsimp only [n0]; omega
  have hsum_hi : n0 + j + 4 < 2 ^ (2 ^ (k + 1)) := by
    have hpow_succ : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
    have hmul : 2 ^ (2 ^ (k + 1)) = 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by rw [hpow_succ, pow_add]
    have hle2 : n0 + j + 4 ≤ 2 * 2 ^ (2 ^ k) := by dsimp only [n0]; omega
    have hlt : 2 * 2 ^ (2 ^ k) < 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by nlinarith
    omega
  have hlog1_lo : 2 ^ k ≤ Nat.log 2 (n0 + j + 4) :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hsum_lo
  have hlog1_hi : Nat.log 2 (n0 + j + 4) < 2 ^ (k + 1) :=
    (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hsum_hi
  have hlog2_lo : k ≤ Nat.log 2 (Nat.log 2 (n0 + j + 4)) :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hlog1_lo
  have hlog2_hi : Nat.log 2 (Nat.log 2 (n0 + j + 4)) < k + 1 :=
    (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlog1_hi
  omega

private theorem c84_irrational_of_iterated_log_floor_all_real (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n) {c C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) -
      (1 + c / ((Nat.log 2 (Nat.log 2 (n + 4)) + 1 : ℕ) : ℝ))| ≤ C * ρ ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  let m : ℕ → ℕ := fun n => Nat.log 2 (Nat.log 2 (n + 4)) + 1
  have hm_pos : ∀ n, 0 < m n := fun n => Nat.succ_pos _
  have hm_le : ∀ n, m n ≤ n + 2 := fun n => by
    dsimp only [m]
    cases n with
    | zero => decide
    | succ k =>
      have h2 : Nat.log 2 (Nat.log 2 (k + 1 + 4)) ≤ Nat.log 2 (k + 1 + 4) := Nat.log_le_self 2 _
      have h3 : Nat.log 2 (k + 1 + 4) < k + 3 := by
        refine (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr ?_
        have hpow_ge : ∀ t : ℕ, t + 5 < 2 ^ (t + 3) := by
          intro t
          induction t with
          | zero => decide
          | succ u ih =>
            have hpow : 2 ^ (u + 1 + 3) = 2 * 2 ^ (u + 3) := by
              rw [show u + 1 + 3 = (u + 3) + 1 by omega, pow_succ, mul_comm]
            omega
        have := hpow_ge k
        omega
      omega
  have hm_top : Filter.Tendsto m Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro K
    refine ⟨2 ^ (2 ^ K), fun n hn => ?_⟩
    dsimp only [m]
    have h1 : 2 ^ K ≤ Nat.log 2 (n + 4) :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
    have h1pos : 0 < Nat.log 2 (n + 4) := by
      have : 1 ≤ 2 ^ K := Nat.one_le_pow _ _ (by decide)
      omega
    have h2 : K ≤ Nat.log 2 (Nat.log 2 (n + 4)) :=
      (Nat.le_log_iff_pow_le (by decide) (Nat.ne_of_gt h1pos)).mpr h1
    omega
  refine c84_irrational_of_doubling_plateau_all_real b m hpos hm_pos hm_le hm_top hρ0 hρ1 happrox ?_
  intro N
  let k := max 3 N
  have hk3 : 3 ≤ k := le_max_left 3 N
  have hconst := c84_log_log_const_on_doubling k hk3
  refine ⟨2 ^ (2 ^ k) - 4, ?_, hconst.1, fun j hj => ?_⟩
  · have h1 : k < 2 ^ k := Nat.lt_two_pow_self
    have h2 : 2 ^ k + 4 ≤ 2 ^ (2 ^ k) := by
      have hk8 : 8 ≤ 2 ^ k := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk3)
      have : 2 * 2 ^ k ≤ 2 ^ (2 ^ k) := by
        have hlt : 2 ^ k < 2 ^ (2 ^ k - 1) := by
          have : 2 ^ k - 1 ≥ 7 := by omega
          have h4 : ∀ t ≥ 4, t + 1 < 2 ^ t := by
            intro t ht
            induction t, ht using Nat.le_induction with
            | base => decide
            | succ r _ ihr => rw [pow_succ]; omega
          have := h4 (2 ^ k - 1) (by omega)
          omega
        have heq : 2 ^ (2 ^ k) = 2 * 2 ^ (2 ^ k - 1) := by
          cases h2k : 2 ^ k with
          | zero => omega
          | succ u => rw [pow_succ, mul_comm]; rfl
        omega
      omega
    have hkN : N ≤ k := le_max_right 3 N
    omega
  · dsimp only [m]
    have h0 := hconst.2 0 (Nat.zero_le _)
    have hj' := hconst.2 j hj
    simp only [add_zero] at h0
    rw [h0, hj']

private lemma c84_rat_floor_int_step {p0 q0 p1 q1 P0 P1 : ℕ} {A b0 b1 : ℝ}
    (_hp0 : 0 < p0) (hq0 : 0 < q0) (hp1 : 0 < p1) (hq1 : 0 < q1) (hP0 : 0 < P0)
    (hA : 16 ≤ A)
    (hθ0_lo : b0 ≤ A * ((p0 : ℝ) / (q0 : ℝ))) (hθ0_hi : A * ((p0 : ℝ) / (q0 : ℝ)) < b0 + 1)
    (hθ1_lo : b1 ≤ A ^ 2 * ((p1 : ℝ) / (q1 : ℝ))) (hθ1_hi : A ^ 2 * ((p1 : ℝ) / (q1 : ℝ)) < b1 + 1)
    (hb0_lo : (3 / 4 : ℝ) * A ≤ b0) (hb0_hi : b0 ≤ (5 / 4 : ℝ) * A)
    (hb1_lo : (3 / 4 : ℝ) * A ^ 2 ≤ b1) (hb1_hi : b1 ≤ (5 / 4 : ℝ) * A ^ 2)
    (hrig_lo : (1 / 2 : ℝ) * A⁻¹ ≤ b0 ^ 2 / b1 - (P1 : ℝ) / (P0 : ℝ))
    (hrig_hi : b0 ^ 2 / b1 - (P1 : ℝ) / (P0 : ℝ) ≤ 2 * A⁻¹) :
    A ≤ 12 * (q0 : ℝ) ^ 2 * (q1 : ℝ) * (P0 : ℝ) := by
  have hdiff := c70_rat_floor_ratio_diff_bounds hA hθ0_lo hθ0_hi hθ1_lo hθ1_hi hb0_lo hb0_hi hb1_lo hb1_hi
  have hApos : 0 < A := by linarith
  have hq0pos : (0 : ℝ) < q0 := by exact_mod_cast hq0
  have hp1pos : (0 : ℝ) < p1 := by exact_mod_cast hp1
  have hq1pos : (0 : ℝ) < q1 := by exact_mod_cast hq1
  have hP0pos : (0 : ℝ) < P0 := by exact_mod_cast hP0
  have hlo : (1 / 2 : ℝ) / A - 3 / A ^ 2 ≤
      ((p0 : ℝ) / (q0 : ℝ)) ^ 2 / ((p1 : ℝ) / (q1 : ℝ)) - (P1 : ℝ) / (P0 : ℝ) := by
    have hadd := add_le_add hdiff.1 hrig_lo
    simp only [div_eq_mul_inv] at hadd ⊢
    linarith
  have hhi : ((p0 : ℝ) / (q0 : ℝ)) ^ 2 / ((p1 : ℝ) / (q1 : ℝ)) - (P1 : ℝ) / (P0 : ℝ) ≤ 6 / A := by
    have hadd := add_le_add hdiff.2.1 hrig_hi
    simp only [div_eq_mul_inv] at hadd ⊢
    linarith
  have hpos_lo : (0 : ℝ) < (1 / 2 : ℝ) / A - 3 / A ^ 2 := by
    have : 3 / A ^ 2 < (1 / 2 : ℝ) / A := by
      rw [div_lt_div_iff₀ (by positivity) hApos]
      nlinarith
    linarith
  let Z : ℤ := (p0 : ℤ) ^ 2 * (q1 : ℤ) * (P0 : ℤ) - (q0 : ℤ) ^ 2 * (p1 : ℤ) * (P1 : ℤ)
  have hZ_eq : (Z : ℝ) = ((q0 : ℝ) ^ 2 * (p1 : ℝ) * (P0 : ℝ)) *
      (((p0 : ℝ) / (q0 : ℝ)) ^ 2 / ((p1 : ℝ) / (q1 : ℝ)) - (P1 : ℝ) / (P0 : ℝ)) := by
    dsimp only [Z]
    push_cast
    field_simp
  have hZ_pos : (0 : ℝ) < (Z : ℝ) := by
    rw [hZ_eq]
    exact mul_pos (by positivity) (lt_of_lt_of_le hpos_lo hlo)
  have hZ_ge1 : (1 : ℝ) ≤ (Z : ℝ) := by
    have hZ_int_pos : (0 : ℤ) < Z := by exact_mod_cast hZ_pos
    have : (1 : ℤ) ≤ Z := by omega
    exact_mod_cast this
  have hp1_le : (p1 : ℝ) ≤ 2 * (q1 : ℝ) := (div_le_iff₀ hq1pos).mp hdiff.2.2
  have hZ_le : (Z : ℝ) ≤ 12 * (q0 : ℝ) ^ 2 * (q1 : ℝ) * (P0 : ℝ) / A := by
    rw [hZ_eq]
    have h1 : ((q0 : ℝ) ^ 2 * (p1 : ℝ) * (P0 : ℝ)) *
        (((p0 : ℝ) / (q0 : ℝ)) ^ 2 / ((p1 : ℝ) / (q1 : ℝ)) - (P1 : ℝ) / (P0 : ℝ)) ≤
        ((q0 : ℝ) ^ 2 * (p1 : ℝ) * (P0 : ℝ)) * (6 / A) :=
      mul_le_mul_of_nonneg_left hhi (by positivity)
    have h2 : ((q0 : ℝ) ^ 2 * (p1 : ℝ) * (P0 : ℝ)) * (6 / A) ≤
        ((q0 : ℝ) ^ 2 * (2 * (q1 : ℝ)) * (P0 : ℝ)) * (6 / A) := by
      gcongr
    calc (q0 : ℝ) ^ 2 * (p1 : ℝ) * (P0 : ℝ) *
          (((p0 : ℝ) / (q0 : ℝ)) ^ 2 / ((p1 : ℝ) / (q1 : ℝ)) - (P1 : ℝ) / (P0 : ℝ))
        ≤ (q0 : ℝ) ^ 2 * (2 * (q1 : ℝ)) * (P0 : ℝ) * (6 / A) := le_trans h1 h2
      _ = 12 * (q0 : ℝ) ^ 2 * (q1 : ℝ) * (P0 : ℝ) / A := by ring
  have h1_le := le_trans hZ_ge1 hZ_le
  simpa only [one_mul] using (le_div_iff₀ hApos).mp h1_le

private theorem c84_irrational_of_rat_floor_io (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    (hio : ∀ N : ℕ, ∃ n ≥ N, ∃ p0 q0 p1 q1 : ℕ,
      0 < p0 ∧ 0 < q0 ∧ 0 < p1 ∧ 0 < q1 ∧
      b n = Nat.floor ((2 : ℝ) ^ (2 ^ n) * ((p0 : ℝ) / (q0 : ℝ))) ∧
      b (n + 1) = Nat.floor ((2 : ℝ) ^ (2 ^ (n + 1)) * ((p1 : ℝ) / (q1 : ℝ))) ∧
      ((q0 : ℝ) ^ 2 * (q1 : ℝ)) ≤ (2 : ℝ) ^ (2 ^ n) / (4 : ℝ) ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  by_contra hrat
  obtain ⟨u, v, hu, hv, _, hsum, hlt, hu_step, hv_step, hrig⟩ :=
    c69_rat_sum_ratio_rigidity_bounds b hpos hlim hrat
  have hP_le := c22_P_le_r_pow b u v hpos hlim hu hv hsum hlt hu_step hv_step (2 : ℝ) (by norm_num)
  have hband : ∀ᶠ n in Filter.atTop,
      (3 / 4 : ℝ) ≤ (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) ∧ (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) ≤ 5 / 4 := by
    have hmem : Set.Ioo (3 / 4 : ℝ) (5 / 4 : ℝ) ∈ nhds (1 : ℝ) :=
      Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hlim.eventually hmem] with n hn
    exact ⟨le_of_lt hn.1, le_of_lt hn.2⟩
  have hband1 := (Filter.tendsto_add_atTop_nat 1).eventually hband
  have h_all : ∀ᶠ n in Filter.atTop,
      4 ≤ n ∧
      (c5_P b u v n : ℝ) ≤ (2 : ℝ) ^ n ∧
      ((3 / 4 : ℝ) ≤ (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) ∧ (b n : ℝ) / (2 : ℝ) ^ (2 ^ n) ≤ 5 / 4) ∧
      ((3 / 4 : ℝ) ≤ (b (n + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (n + 1)) ∧ (b (n + 1) : ℝ) / (2 : ℝ) ^ (2 ^ (n + 1)) ≤ 5 / 4) ∧
      ((1 / 2 : ℝ) * ((2 : ℝ) ^ (2 ^ n))⁻¹ ≤
          (b n : ℝ) ^ 2 / (b (n + 1) : ℝ) - (c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ) ∧
        (b n : ℝ) ^ 2 / (b (n + 1) : ℝ) - (c5_P b u v (n + 1) : ℝ) / (c5_P b u v n : ℝ) ≤
          2 * ((2 : ℝ) ^ (2 ^ n))⁻¹) := by
    filter_upwards [Filter.eventually_ge_atTop 4, hP_le, hband, hband1, hrig]
      with n hn4 hPn hb0 hb1 hr
    exact ⟨hn4, hPn, hb0, hb1, hr⟩
  rw [Filter.eventually_atTop] at h_all
  obtain ⟨N0, hN0⟩ := h_all
  obtain ⟨n, hn_ge, p0, q0, p1, q1, hp0, hq0, hp1, hq1, hfl0, hfl1, hqbound⟩ := hio (max N0 5)
  have hn_N0 : N0 ≤ n := le_trans (le_max_left _ _) hn_ge
  have hn_5 : 5 ≤ n := le_trans (le_max_right _ _) hn_ge
  obtain ⟨hn4, hPn, hb0, hb1, hr⟩ := hN0 n hn_N0
  let A : ℝ := (2 : ℝ) ^ (2 ^ n)
  have hA_sq : A ^ 2 = (2 : ℝ) ^ (2 ^ (n + 1)) := by
    dsimp only [A]; rw [← pow_mul, pow_succ]
  have hA16 : 16 ≤ A := by
    dsimp only [A]
    have h4le : 4 ≤ 2 ^ n := le_trans (by decide : 4 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hn4)
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (2 : ℝ) ^ (2 ^ n) := pow_le_pow_right₀ (by norm_num) h4le
  have hApos : 0 < A := by linarith
  have hθ0_lo : (b n : ℝ) ≤ A * ((p0 : ℝ) / (q0 : ℝ)) := by
    rw [hfl0]; exact Nat.floor_le (by positivity)
  have hθ0_hi : A * ((p0 : ℝ) / (q0 : ℝ)) < (b n : ℝ) + 1 := by
    rw [hfl0]; exact Nat.lt_floor_add_one _
  have hθ1_lo : (b (n + 1) : ℝ) ≤ A ^ 2 * ((p1 : ℝ) / (q1 : ℝ)) := by
    rw [hfl1, hA_sq]; exact Nat.floor_le (by positivity)
  have hθ1_hi : A ^ 2 * ((p1 : ℝ) / (q1 : ℝ)) < (b (n + 1) : ℝ) + 1 := by
    rw [hfl1, hA_sq]; exact Nat.lt_floor_add_one _
  have hb0_lo : (3 / 4 : ℝ) * A ≤ (b n : ℝ) := (le_div_iff₀ hApos).mp hb0.1
  have hb0_hi : (b n : ℝ) ≤ (5 / 4 : ℝ) * A := (div_le_iff₀ hApos).mp hb0.2
  have hb1_lo : (3 / 4 : ℝ) * A ^ 2 ≤ (b (n + 1) : ℝ) := by
    rw [hA_sq]; exact (le_div_iff₀ (by positivity)).mp hb1.1
  have hb1_hi : (b (n + 1) : ℝ) ≤ (5 / 4 : ℝ) * A ^ 2 := by
    rw [hA_sq]; exact (div_le_iff₀ (by positivity)).mp hb1.2
  have hstep := c84_rat_floor_int_step hp0 hq0 hp1 hq1 (c5_P_pos b u v hpos hu hv n) hA16
    hθ0_lo hθ0_hi hθ1_lo hθ1_hi hb0_lo hb0_hi hb1_lo hb1_hi hr.1 hr.2
  have hprod : 12 * (q0 : ℝ) ^ 2 * (q1 : ℝ) * (c5_P b u v n : ℝ) ≤ 12 * (A / (4 : ℝ) ^ n) * (2 : ℝ) ^ n := by
    have h1 : (q0 : ℝ) ^ 2 * (q1 : ℝ) * (c5_P b u v n : ℝ) ≤ (A / (4 : ℝ) ^ n) * (2 : ℝ) ^ n :=
      mul_le_mul hqbound hPn (by positivity) (by positivity)
    linarith
  have hsimp : 12 * (A / (4 : ℝ) ^ n) * (2 : ℝ) ^ n = A * (12 / (2 : ℝ) ^ n) := by
    have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    rw [h4]
    have h2pos : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
  have hsmall : 12 < (2 : ℝ) ^ n := by
    have h32 : (32 : ℝ) ≤ (2 : ℝ) ^ n := by
      calc (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
        _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn_5
    linarith
  have hltA : A * (12 / (2 : ℝ) ^ n) < A := by
    have : 12 / (2 : ℝ) ^ n < 1 := (div_lt_one (by positivity)).mpr hsmall
    nlinarith
  linarith

theorem irrational_of_harmonic_floor_all_real (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n) (c : ℝ)
    (hfloor : ∀ᶠ n in Filter.atTop,
      b n = Nat.floor ((2 : ℝ) ^ (2 ^ n) * (1 + c / ((n : ℝ) + 1)))) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) :=
  c68_irrational_of_harmonic_floor_all_real b hpos c hfloor

theorem irrational_of_harmonic_ceil_all_real (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n) (c : ℝ)
    (hceil : ∀ᶠ n in Filter.atTop,
      b n = Nat.ceil ((2 : ℝ) ^ (2 ^ n) * (1 + c / ((n : ℝ) + 1)))) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) :=
  c68_irrational_of_harmonic_ceil_all_real b hpos c hceil

theorem irrational_of_harmonic_exp_err_all_real (b : ℕ → ℕ) (hpos : ∀ n, 0 < b n) (c : ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (herr_exp : ∀ᶠ n in Filter.atTop,
      |(b n : ℝ) - (2 : ℝ) ^ (2 ^ n) * (1 + c / ((n : ℝ) + 1))| ≤ C * (2 : ℝ) ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) :=
  c68_irrational_of_harmonic_exp_err_all_real b hpos c hC herr_exp

theorem irrational_of_plateau_ratio_explosion (b m : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n) (hm_pos : ∀ n, 0 < m n)
    (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    {c C ρ B : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hm_rho : Filter.Tendsto (fun n => (m n : ℝ) * ρ ^ n) Filter.atTop (nhds 0))
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - (1 + c / (m n : ℝ))| ≤ C * ρ ^ n)
    (hplat : ∀ N : ℕ, ∃ n0 ≥ N, ∃ L ≥ 1,
      (∀ j ≤ L, m (n0 + j) = m n0) ∧
      (∑ k ∈ Finset.range n0, (1 : ℝ) / (m k : ℝ)) ≤ B * (L : ℝ)) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) :=
  c78_irrational_of_plateau_ratio_explosion b m hpos hm_pos hm_top hρ0 hρ1 hm_rho happrox hplat

theorem irrational_of_log2_perturbation_all_real (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n) {c C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) -
      (1 + c / ((Nat.log 2 (n + 2) + 1 : ℕ) : ℝ))| ≤ C * ρ ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) :=
  c78_irrational_of_log2_perturbation_all_real b hpos hρ0 hρ1 happrox

theorem irrational_of_sqrt_floor_perturbation_all_real (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n) {c C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) -
      (1 + c / ((Nat.sqrt (n + 1) : ℕ) : ℝ))| ≤ C * ρ ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) :=
  c78_irrational_of_sqrt_floor_perturbation_all_real b hpos hρ0 hρ1 happrox

theorem irrational_of_subharmonic_rat_root_floor_all_real (b m : ℕ → ℕ) (a d : ℕ)
    (ha : 1 ≤ a) (had : a < d) (hpos : ∀ n, 0 < b n)
    (hm_spec : ∀ n, (m n) ^ d ≤ (n + 1) ^ a ∧ (n + 1) ^ a < (m n + 1) ^ d)
    {c C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - (1 + c / (m n : ℝ))| ≤ C * ρ ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) := by
  have hspec := c79_ratRootFloor_spec a d ha had
  have hm_eq : ∀ n, m n = c76_ratRootFloor a d n := by
    intro n
    have hmn_le : m n ≤ n + 1 := by
      by_contra hgt
      push Not at hgt
      have h2 : (n + 1) ^ a ≤ (n + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos n) (le_of_lt had)
      have h3 : (n + 1) ^ d < (m n) ^ d := Nat.pow_lt_pow_left hgt (by omega)
      have h4 : (m n) ^ d ≤ (n + 1) ^ a := (hm_spec n).1
      omega
    have hle1 : m n ≤ c76_ratRootFloor a d n := hspec.2.2.1 n (m n) hmn_le (hm_spec n).1
    have hle2 : c76_ratRootFloor a d n ≤ m n := by
      by_contra hgt
      push Not at hgt
      have hge : m n + 1 ≤ c76_ratRootFloor a d n := hgt
      have hpow : (m n + 1) ^ d ≤ (c76_ratRootFloor a d n) ^ d := Nat.pow_le_pow_left hge d
      have hle_na := hspec.2.1 n
      have hlt_na := (hm_spec n).2
      omega
    exact le_antisymm hle1 hle2
  refine c79_irrational_of_subharmonic_rat_plateau_all_real b a d ha had hpos (c := c) (C := C) hρ0 hρ1 ?_
  intro n
  simpa only [hm_eq n] using happrox n

theorem irrational_of_doubling_plateau_all_real (b m : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n) (hm_pos : ∀ n, 0 < m n)
    (hm_le : ∀ n, m n ≤ n + 2)
    (hm_top : Filter.Tendsto m Filter.atTop Filter.atTop)
    {c C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - (1 + c / (m n : ℝ))| ≤ C * ρ ^ n)
    (hdbl : ∀ N : ℕ, ∃ n0 ≥ N, 1 ≤ n0 ∧ ∀ j ≤ n0, m (n0 + j) = m n0) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) :=
  c84_irrational_of_doubling_plateau_all_real b m hpos hm_pos hm_le hm_top hρ0 hρ1 happrox hdbl

theorem irrational_of_iterated_log_floor_all_real (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n) {c C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) -
      (1 + c / ((Nat.log 2 (Nat.log 2 (n + 4)) + 1 : ℕ) : ℝ))| ≤ C * ρ ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) :=
  c84_irrational_of_iterated_log_floor_all_real b hpos hρ0 hρ1 happrox

theorem irrational_of_smooth_rat_pow_perturbation (b : ℕ → ℕ)
    {a d s : ℕ} (ha : 1 ≤ a) (hd : 2 ≤ d) (hcop : Nat.Coprime a d) (hs : 0 < s)
    {r : ℤ} (hr : r ≠ 0) (hpos : ∀ n, 0 < b n)
    (y : ℕ → ℝ) (hy_pos : ∀ n, 0 < y n)
    (hy_pow : ∀ n, (y n) ^ d = ((n + 1 : ℕ) : ℝ) ^ a)
    {C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) - (1 + ((r : ℝ) / (s : ℝ)) / y n)| ≤ C * ρ ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) :=
  c84_irrational_of_smooth_rat_pow_perturbation b ha hd hcop hs hr hpos y hy_pos hy_pow hρ0 hρ1 happrox

theorem irrational_of_real_sqrt_perturbation_rat (b : ℕ → ℕ)
    {s : ℕ} (hs : 0 < s) {r : ℤ} (hr : r ≠ 0) (hpos : ∀ n, 0 < b n)
    {C ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (happrox : ∀ n, |(b n : ℝ) / (2 : ℝ) ^ (2 ^ n) -
      (1 + ((r : ℝ) / (s : ℝ)) / Real.sqrt ((n + 1 : ℕ) : ℝ))| ≤ C * ρ ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) :=
  c84_irrational_of_real_sqrt_perturbation_rat b hs hr hpos hρ0 hρ1 happrox

theorem irrational_of_rat_floor_io (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    (hio : ∀ N : ℕ, ∃ n ≥ N, ∃ p0 q0 p1 q1 : ℕ,
      0 < p0 ∧ 0 < q0 ∧ 0 < p1 ∧ 0 < q1 ∧
      b n = Nat.floor ((2 : ℝ) ^ (2 ^ n) * ((p0 : ℝ) / (q0 : ℝ))) ∧
      b (n + 1) = Nat.floor ((2 : ℝ) ^ (2 ^ (n + 1)) * ((p1 : ℝ) / (q1 : ℝ))) ∧
      ((q0 : ℝ) ^ 2 * (q1 : ℝ)) ≤ (2 : ℝ) ^ (2 ^ n) / (4 : ℝ) ^ n) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) :=
  c84_irrational_of_rat_floor_io b hpos hlim hio

theorem irrational_of_mult_curvature_forbidden_band_io (b : ℕ → ℕ)
    (hpos : ∀ n, 0 < b n)
    (hlim : Filter.Tendsto (fun n => (b n : ℝ) / (2 : ℝ) ^ (2 ^ n)) Filter.atTop (nhds 1))
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hio : ∃ᶠ n in Filter.atTop,
      let κ : ℝ := (b (n + 1) : ℝ) ^ 2 / (b (n + 2) : ℝ) - (b n : ℝ) ^ 2 / (b (n + 1) : ℝ)
      (-(ρ ^ n) ≤ κ ∧ κ ≤ -(4 : ℝ) * ((2 : ℝ) ^ (2 ^ n))⁻¹) ∨
      (-(1 / 4 : ℝ) * ((2 : ℝ) ^ (2 ^ n))⁻¹ ≤ κ ∧ κ ≤ ρ ^ n)) :
    Irrational (∑' n : ℕ, (1 : ℝ) / (b n : ℝ)) :=
  c70_irrational_of_mult_curvature_forbidden_band_io b hpos hlim hρ0 hρ1 hio

end Erdos263
