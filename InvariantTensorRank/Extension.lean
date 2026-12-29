module

public import InvariantTensorRank.Specialization

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Tensor
variable {K E ι : Type*} [Field K] [Field E] [Fintype ι] [DecidableEq ι]
variable {I : ι → Type*} [∀ i, Fintype (I i)] [Algebra K E]

/-- All entries of one decomposition specialize to a finite extension of K. -/
theorem descend_arbitrary (X : (∀ i, I i) → K) {r : ℕ} (hr : 0 < r) :
    asymptoticRank X ^ r ≤ rank (algebraMap K E ∘ power X r) := by
  let Y := algebraMap K E ∘ power X r
  obtain ⟨a,u,hu⟩ := rank_spec Y
  let v : Fin (rank Y) × (Σ i, Fin r → I i) → E := fun t => u t.1 t.2.1 t.2.2
  let S := Set.range a ∪ Set.range v
  let R := Algebra.adjoin K S
  have hR : Algebra.FiniteType K R := Algebra.FiniteType.adjoin_of_finite
    ((Set.finite_range a).union (Set.finite_range v))
  let b : Fin (rank Y) → R := fun j =>
    ⟨a j,Algebra.subset_adjoin (Or.inl ⟨j,rfl⟩)⟩
  let w : Fin (rank Y) → ∀ i, (Fin r → I i) → R := fun j i t =>
    ⟨u j i t,Algebra.subset_adjoin (Or.inr ⟨(j,⟨i,t⟩),rfl⟩)⟩
  obtain ⟨m,hm⟩ := Ideal.exists_maximal R
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (R ⧸ m)
  let φ := Ideal.Quotient.mkₐ K m
  refine (descend_power (E := R ⧸ m) X hr).trans (Nat.cast_le.mpr
    (rank_le ⟨fun j => φ (b j),fun j i t => φ (w j i t),fun x => ?_⟩))
  have he : algebraMap K R (power X r x) = ∑ j, b j * ∏ i, w j i (x i) := by
    apply (show Function.Injective R.val from Subtype.val_injective)
    simp only [map_sum,map_mul,map_prod]
    exact hu x
  simpa only [Function.comp_apply,AlgHom.commutes,map_sum,map_mul,map_prod] using congrArg φ he

/-- No algebraicity or characteristic hypothesis is needed for asymptotic rank. -/
theorem arbitrary_extension (X : (∀ i, I i) → K) :
    asymptoticRank (algebraMap K E ∘ X) = asymptoticRank X := by
  refine le_antisymm (asymptotic_extend _ _) (le_ciInf fun n => ?_)
  have hle := descend_arbitrary (E := E) X (r := n+1) (by omega)
  rw [← power_extend] at hle
  by_contra! h'
  have hh := pow_lt_pow_left₀ h' (root_nonneg _ _) (show n+1 ≠ 0 by omega)
  rw [rootRank, Real.rpow_inv_natCast_pow (by positivity) (by omega)] at hh
  exact (not_lt_of_ge hle) hh

end Tensor
end InvariantTensorRank
