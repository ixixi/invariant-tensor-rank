module

public import InvariantTensorRank.Binary
public import InvariantTensorRank.Extension

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Tensor

variable {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable {I : ι → Type*} [∀ i, Fintype (I i)]

theorem asymptotic_power (X : (∀ i, I i) → K) (m : ℕ) :
    asymptoticRank (power X m) = asymptoticRank X ^ m := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨z,hz,hz'⟩ := exists_between h
    have ha : 0 < z := lt_of_le_of_lt (pow_nonneg (asymptotic_nonneg X) _) hz
    have hpos : m ≠ 0 := by
      intro hm
      subst m
      rw [pow_zero] at hz
      have hu := (asymptotic_le_rank (power X 0)).trans (Nat.cast_le.mpr (rank_power X 0))
      rw [pow_zero,Nat.cast_one] at hu
      exact (hz.trans hz').not_ge hu
    have hlt : asymptoticRank X < z ^ (m:ℝ)⁻¹ := by
      apply (pow_lt_pow_iff_left₀ (asymptotic_nonneg X) (by positivity) hpos).mp
      rwa [Real.rpow_inv_natCast_pow ha.le hpos]
    obtain ⟨n,hn⟩ := exists_lt_of_ciInf_lt hlt
    have h₁ := pow_lt_pow_left₀ hz' ha.le (show n+1 ≠ 0 by omega)
    have h₂ := pow_lt_pow_left₀ hn (root_nonneg _ _) (show n+1 ≠ 0 by omega)
    rw [rootRank,Real.rpow_inv_natCast_pow (by positivity) (by omega)] at h₂
    have h₃ := pow_lt_pow_left₀ h₂ (by positivity) hpos
    rw [← pow_mul,Nat.mul_comm (n+1),pow_mul,Real.rpow_inv_natCast_pow ha.le hpos,
      ← Nat.cast_pow] at h₃
    have h₄ : rank (power (power X m) (n+1)) ≤ rank (power X ((n+1)*m)) := by
      let f (i : ι) (x : Fin (n+1) → Fin m → I i) (j : Fin ((n+1)*m)) :=
        x (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
      have e : power (power X m) (n+1) = pull (power X ((n+1)*m)) f := by
        funext x
        unfold pull power
        rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
        simp only [f,Equiv.symm_apply_apply]
      rw [e]
      exact rank_pull _ _
    exact (lt_irrefl _ (h₁.trans_le ((asymptotic_pow _ (by omega)).trans
      (Nat.cast_le.mpr (h₄.trans (rank_power_mul X (n+1) m)))) |>.trans h₃))
  · refine le_ciInf fun n => ?_
    apply (pow_le_pow_iff_left₀ (pow_nonneg (asymptotic_nonneg X) _) (root_nonneg _ _)
      (show n+1 ≠ 0 by omega)).mp
    rw [rootRank,Real.rpow_inv_natCast_pow (by positivity) (by omega),← pow_mul,
      Nat.mul_comm m]
    by_cases hm : m = 0
    · subst m
      rw [mul_zero,pow_zero]
      have h : power (power X 0) (n+1) ≠ 0 := by
        intro hz
        simpa [power] using congrFun hz (fun i j k => Fin.elim0 k)
      exact (one_le_asymptotic h).trans (asymptotic_le_rank _)
    exact (asymptotic_pow X (Nat.mul_pos (Nat.succ_pos _) (Nat.pos_of_ne_zero hm))).trans
      (Nat.cast_le.mpr (rank_reindex_power _ _ _))

theorem fixed_power (X : (∀ i, I i) → K) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ p : ℕ, (rank (power X p) : ℝ) ≤
      C * (2 ^ ε) ^ p * asymptoticRank (power X p) := by
  have ha := Real.one_lt_rpow (x := 2) (by norm_num) hε
  by_cases hz : X = 0
  · refine ⟨1,le_rfl,fun p => ?_⟩
    rw [asymptotic_power]
    have h : rank X = 0 := (Tensor.rank_zero_iff _).mpr hz
    refine (Nat.cast_le.mpr (rank_power X p)).trans ?_
    cases p with
    | zero => simp
    | succ p => rw [h,zero_pow (Nat.succ_ne_zero _),Nat.cast_zero]
                have := asymptotic_nonneg X
                positivity
  have hx := one_le_asymptotic hz
  obtain ⟨C,hC,h⟩ := geometric X (one_le_mul_of_one_le_of_one_le ha.le hx)
    (lt_mul_of_one_lt_left (by linarith) ha)
  refine ⟨C,hC,fun p => ?_⟩
  rw [asymptotic_power,mul_assoc,← mul_pow]
  exact h p

end Tensor

open Tensor
variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
variable {K : Type*} [Field K]
theorem fixed_bundle {I : J → ι → Type*} [∀ j i, Fintype (I j i)]
    (X : ∀ j, (∀ i, I j i) → K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n : J → ℕ),
      (rank (bundle X n) : ℝ) ≤ C * (2 ^ ε) ^ (∑ j, n j) * asymptoticRank (bundle X n) := by
  classical
  let a := (2 : ℝ) ^ (ε/2)
  have ha : 1 < a := Real.one_lt_rpow (by norm_num) (by positivity)
  have ha' : 0 < a := by linarith
  obtain ⟨d,hd⟩ := (Set.finite_range (fun j => Fintype.card (∀ i, I j i))).bddAbove
  let D := d+1
  have hD : 1 ≤ (D : ℝ) := by unfold D; norm_cast; omega
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt ((D : ℝ) ^ Fintype.card J) ha
  let M := m+1
  have hM : 0 < M := Nat.succ_pos _
  have hpow : (D : ℝ) ^ Fintype.card J ≤ a ^ M := hm.le.trans
    (pow_le_pow_right₀ ha.le (Nat.le_succ _))
  choose B hB hb using fun v : J → Fin (M+1) => fixed_power (bundle X (fun j => (v j).val)) (show 0 < ε/2 by positivity)
  obtain ⟨b,hb'⟩ := (Set.finite_range B).bddAbove
  let C := max b 1
  have hC : 1 ≤ C := le_max_right _ _
  refine ⟨C * (D : ℝ)^M,one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hD),
    fun n => ?_⟩
  let l := ∑ j, n j
  obtain ⟨p,v,r,en,hp,hr⟩ := bundle_blocks n hM
  let V := fun j => (v j).val
  let W := power (bundle X V) p
  have hupper : rank (bundle X n) ≤ rank W * rank (bundle X r) := by
    rw [en]
    exact bundle_add X V r p
  have hα := asymptotic_nonneg (bundle X n)
  by_cases hz : bundle X r = 0
  · rw [(Tensor.rank_zero_iff _).mpr hz,mul_zero] at hupper
    rw [Nat.eq_zero_of_le_zero hupper,Nat.cast_zero]
    positivity
  have hl : asymptoticRank W ≤ asymptoticRank (bundle X n) := by
    rw [en]
    exact bundle_lower X V r p hz
  have hW : (rank W : ℝ) ≤ C * a ^ l * asymptoticRank (bundle X n) := by
    refine (hb v p).trans ?_
    exact mul_le_mul (mul_le_mul ((hb' (Set.mem_range_self v)).trans (le_max_left _ _))
      (pow_le_pow_right₀ ha.le hp) (by positivity) (by positivity)) hl
      (asymptotic_nonneg _) (by positivity)
  have hR : (rank (bundle X r) : ℝ) ≤ (D : ℝ) ^ M * a ^ l := by
    have hu (j : J) : rank (X j) ≤ D :=
      (Tensor.rank_le_card _).trans ((hd (Set.mem_range_self j)).trans (Nat.le_succ _))
    exact le_trans (by exact_mod_cast rank_bundle X r hu)
      (residual_power_bound hD ha.le hM hpow hr)
  have he : (2 : ℝ)^ε = a*a := by
    unfold a
    rw [← Real.rpow_add (by norm_num),add_halves]
  rw [he,mul_pow]
  refine (Nat.cast_le.mpr hupper).trans ?_
  rw [Nat.cast_mul]
  exact (mul_le_mul hW hR (by positivity) (by positivity)).trans_eq (by unfold l; ring)

end InvariantTensorRank
