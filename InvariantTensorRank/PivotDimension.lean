module

public import InvariantTensorRank.Rational

@[expose] public section
noncomputable section
namespace InvariantTensorRank
open Tensor
universe u
variable {ι B : Type*} [Fintype ι] [DecidableEq ι] [Fintype B]
variable {I : ι → Type*} [∀ i, Fintype (I i)]

/-- Keep the dimension of the actual span throughout rational descent.
The equations extend simultaneously to every field of characteristic zero. -/
theorem exact_rows (E : Type*) [Field E] [CharZero E] [IsAlgClosed E]
    [Algebra.IsAlgebraic ℚ E] [IsGalois ℚ E] (β : (∀ i, I i) → B) {z : ℝ} (hz : 1 ≤ z) :
    let W := Submodule.span E {x : B → E | asymptoticRank (x ∘ β) < z}
    ∃ (r : ℕ) (p : Fin r → B) (A : Fin r → B → ℚ),
      r = Module.finrank E W ∧ r ≤ Fintype.card B ∧
      (∀ j, algebraMap ℚ E ∘ A j ∈ W) ∧ (∀ j, asymptoticRank (A j ∘ β) ≤ r * z) ∧
      (∀ x ∈ W, ∀ b, x b = ∑ j, x (p j) * algebraMap ℚ E (A j b)) ∧
      ∀ (K : Type u) [Field K] [CharZero K] (x : B → K), asymptoticRank (x ∘ β) < z →
        ∀ b, x b = ∑ j, x (p j) * algebraMap ℚ K (A j b) := by
  let S := {x : B → E | asymptoticRank (x ∘ β) < z}
  let W := Submodule.span E S
  have hs : ∀ (σ : E ≃ₐ[ℚ] E), ∀ x ∈ S, σ ∘ x ∈ S := by
    intro σ x hx
    exact (asymptotic_extend σ.toAlgHom.toRingHom (x ∘ β)).trans_lt hx
  obtain ⟨r,p,A,hr,hA,he⟩ := fixed_rows (S := S) hs
  let M : W →ₗ[E] (Fin r → E) := LinearMap.pi fun j => (LinearMap.proj (p j)).comp W.subtype
  have hi : Function.Injective M := by
    intro x y h
    refine Subtype.ext (funext fun b => (he _ x.property b).trans (Eq.trans ?_ (he _ y.property b).symm))
    exact Finset.sum_congr rfl fun j _ => congrArg (· * algebraMap ℚ E (A j b)) (congrFun h j)
  have hd : r = Module.finrank E W := le_antisymm hr (by
    simpa only [Module.finrank_pi,Fintype.card_fin] using LinearMap.finrank_le_finrank_of_injective hi)
  refine ⟨r,p,A,hd,hr.trans (W.finrank_le.trans_eq (Module.finrank_pi E)),hA,fun j => ?_,
    he,fun K _ _ => ?_⟩
  · let L : (B → E) →ₗ[E] ((∀ i, I i) → E) :=
      { toFun := fun x => x ∘ β
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    rw [← asymptotic_algebraic (E := E),hd]
    exact asymptotic_span (S := S) (y := algebraMap ℚ E ∘ A j) L hz (fun _ h => h) (hA j)
  · exact specialize_equation (K := K) E β p A (z := z)
      (fun y hy => he y (Submodule.subset_span (show y ∈ S from hy)))

end InvariantTensorRank
