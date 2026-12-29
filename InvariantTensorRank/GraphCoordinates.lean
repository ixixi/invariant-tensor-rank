module

public import InvariantTensorRank.GraphComparison

@[expose] public section
noncomputable section
namespace InvariantTensorRank.Requests
open Tensor Equiv
open scoped Classical
universe v
variable {ι M Q R Γ : Type} [Fintype ι] [DecidableEq ι] [Fintype M] [Fintype Q] [Fintype R]

omit [DecidableEq ι] in
/-- The Kronecker product description holds at every width. -/
theorem broadcast_slots (K : Type*) [Field K] (d : Q) (w : M → ι → Prop) (x : ι → M → Q) :
    broadcast d w K x = ∏ j : M, ∑ b : Q,
      if (fun i => if w j i then b else d) = (fun i => x i j) then (1:K) else 0 := by
  unfold broadcast
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Finset.prod_boole,Finset.mem_univ,true_implies]
  exact if_congr ⟨fun h j => funext fun i => congrFun (congrFun h i) j,
    fun h => funext fun i => funext fun j => congrFun (h j) i⟩ rfl rfl

omit [DecidableEq ι] in
theorem broadcast_reindex (K : Type*) [Field K] (d : Q) (e : Q ≃ R) (w : M → ι → Prop) :
    broadcast d w K = pull (broadcast (e d) w K) (J := fun _ => M → Q)
      (fun _ x => e ∘ x) := by
  funext x
  let f := Equiv.arrowCongr (Equiv.refl M) e
  refine Fintype.sum_equiv f _ _ fun y => ?_
  have h (i : ι) : view (e d) w i (f y) = e ∘ view d w i y := by
    funext j
    by_cases h : w j i <;> simp [view,f,h]
  simp only [h,funext_iff,Function.comp_apply,e.injective.eq_iff]


theorem broadcast_same_width [DecidableEq M] (K : Type*) [Field K] (d : Q) (d' : R) (w : M → ι → Prop)
    (h : Fintype.card Q = Fintype.card R) :
    rank (broadcast d w K) = rank (broadcast d' w K) ∧
      asymptoticRank (broadcast d w K) = asymptoticRank (broadcast d' w K) := by
  let f := Fintype.equivOfCardEq h
  let e := f.trans (Equiv.swap (f d) d')
  have he : e d = d' := by simp [e]
  have h₁ := broadcast_reindex K d e w
  have h₂ := broadcast_reindex K d' e.symm w
  rw [he] at h₁
  rw [e.symm_apply_eq.mpr he.symm] at h₂
  exact ⟨le_antisymm ((congrArg rank h₁).le.trans (rank_pull _ _))
      ((congrArg rank h₂).le.trans (rank_pull _ _)),
    le_antisymm ((congrArg asymptoticRank h₁).le.trans (asymptotic_pull _ _))
      ((congrArg asymptoticRank h₂).le.trans (asymptotic_pull _ _))⟩

/-- Transport the binary estimate to arbitrary width sets and dummy symbols. -/
theorem graph_dyadic (ι Γ : Type) [Fintype ι] [DecidableEq ι]
    [Fintype Γ] [DecidableEq Γ] {r : ℕ} (hr : r = 0 ∨ r.Prime) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type v) [Field K] [CharP K r] (w : Γ → ι → Prop)
      (m : Γ → ℕ) (t : ℕ) (Q : Type) [Fintype Q] (d : Q), Fintype.card Q = 2^t →
      let G := broadcast d (fun j : Tickets m => w j.1) K
      (rank G : ℝ) ≤ C * 2 ^ (η * t * (∑ j, (m j : ℝ))) * asymptoticRank G := by
  obtain ⟨C,hC,h⟩ := graph_characteristic.{v} ι Γ hr hη
  refine ⟨C,hC,fun K _ _ w m t Q _ d hq => ?_⟩
  obtain ⟨hR,hA⟩ := broadcast_same_width K d (fun _ : Fin t => false)
    (fun j : Tickets m => w j.1) (by simpa [Bits] using hq)
  dsimp only
  rw [hR,hA]
  have hh := h K w m t
  rw [← Real.rpow_mul_natCast (by norm_num),Nat.cast_mul,Nat.cast_sum] at hh
  rwa [show η * (t:ℝ) * (∑ j, (m j:ℝ)) = η * ((∑ j, (m j:ℝ))*t) by ring]

end InvariantTensorRank.Requests
