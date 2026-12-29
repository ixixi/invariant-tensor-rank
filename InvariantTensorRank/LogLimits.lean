module

public import InvariantTensorRank.LogRanks

@[expose] public section
noncomputable section
namespace InvariantTensorRank.Requests
open Tensor Word Real Filter Asymptotics
open scoped Classical Topology
universe v

/-- The two asymptotic errors in Corollary 13.3. Only the characteristic,
the leg set and the alphabets stay fixed along the sequence. -/
theorem unlabelled_limits {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (I : ι → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    {r : ℕ} (hr : r = 0 ∨ r.Prime) (K : ℕ → Type v) [∀ n, Field (K n)] [∀ n, CharP (K n) r]
    (p : ∀ n : ℕ, ∀ i, Sym (I i) n) (z : ℕ → ∀ i, I i)
    (s : ℕ → Finset ((∀ i, I i) → ℕ)) (c : ∀ n, ((∀ i, I i) → ℕ) → K n)
    (X : ∀ n, (∀ i, Content (p n i)) → K n) (u : ℕ → ℕ) (m : ℕ → (∀ i, I i) → ℕ)
    (h : ∀ᶠ n in atTop, regular (p n) (z n) ∧ supportBound (p n) (z n) (s n) (c n) (u n) ∧
      (∃ a ∈ s n, (∑ j, a j) = u n) ∧ (X n = ∑ a ∈ s n, c n a • unlabelled (p n) (z n) (K n) a) ∧
      0 < u n ∧ m n ∈ s n ∧ ∀ a ∈ s n, rate (z n) (K n) a ≤ rate (z n) (K n) (m n))
    (hsmall : (fun n => (u n : ℝ)) =o[atTop] (fun n => (n:ℝ))) :
    let x := fun n : ℕ => logb 2 ((n:ℝ)/u n)
    let β := fun n => logb 2 (rate (z n) (K n) (m n))
    ((fun n => logb 2 (asymptoticRank (X n)) - β n * x n) =O[atTop] (fun n => (u n : ℝ))) ∧
    ((fun n => logb 2 (rank (X n)) - β n * x n) =o[atTop] (fun n => (u n : ℝ) * x n)) := by
  let B := widthCost I
  let D := (cost (Fintype.card (∀ i, I i)) B : ℝ) + logb 2 (2*B)
  let x := fun n : ℕ => logb 2 ((n:ℝ)/u n)
  let β := fun n => logb 2 (rate (z n) (K n) (m n))
  have hdiv : Tendsto (fun n : ℕ => (u n:ℝ)/n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hsmall.tendsto_div_nhds_zero,?_⟩
    filter_upwards [h,eventually_gt_atTop 0] with n hn hpos
    have hu := hn.2.2.2.2.1
    exact div_pos (by positivity) (by positivity)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)/u n) atTop atTop := by
    simpa only [Function.comp_def,inv_div] using tendsto_inv_nhdsGT_zero.comp hdiv
  have hx : Tendsto x atTop atTop := (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp ht
  have both (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop,
      |logb 2 (asymptoticRank (X n)) - β n * x n| ≤ D * u n ∧
      |logb 2 (rank (X n)) - β n * x n| ≤ ε * u n * x n := by
    obtain ⟨C,_,hc⟩ := unlabelled_cutoff.{v} I hr he
    filter_upwards [h,ht.eventually (eventually_ge_atTop (B:ℝ)),
      hx.eventually (eventually_ge_atTop (2*(D+logb 2 C)/ε))] with n hn hw hl
    obtain ⟨hz,hs,ha,hX,hu,hm,hM⟩ := hn
    have hb : (B:ℝ) * u n ≤ n := (le_div_iff₀ (by positivity)).mp hw
    exact hc (K n) n (p n) (z n) (s n) (c n) (X n) (u n) hz hs ha hX hu
      (show B * u n ≤ n by exact_mod_cast hb) hl _ hm hM
  constructor
  · refine isBigO_iff.mpr ⟨D,?_⟩
    filter_upwards [both 1 one_pos] with n hn
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ (u n:ℝ) by positivity)]
    exact hn.1
  · rw [isLittleO_iff]
    intro ε he
    filter_upwards [both ε he] with n hn
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    exact hn.2.trans ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left (le_abs_self _) he.le))

end InvariantTensorRank.Requests
