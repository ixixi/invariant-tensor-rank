module

public import InvariantTensorRank.Ordered

@[expose] public section
noncomputable section
namespace InvariantTensorRank
open Tensor
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] {I : ι → Type} [∀ i, Fintype (I i)]
variable (B : OrderedBasis I) {K : Type*} [Field K] [CharZero K]

def entryDual (j : Fin (Fintype.card (∀ i, I i))) (a : ∀ i, I i) : ℚ :=
  B.equivFun (fun x => if a = x then 1 else 0) j

def readCoord (j : Fin (Fintype.card (∀ i, I i))) : ((∀ i, I i) → K) →ₗ[K] K :=
  ∑ a, (algebraMap ℚ K (entryDual B j a)) • (LinearMap.proj a)

theorem readCoord_apply (j : Fin (Fintype.card (∀ i, I i))) (X : (∀ i, I i) → K) :
    readCoord B j X = ∑ a, algebraMap ℚ K (entryDual B j a) * X a := by
  simp [readCoord,LinearMap.sum_apply]

theorem dual_eval (a j : Fin (Fintype.card (∀ i, I i))) :
    readCoord B j (algebraMap ℚ K ∘ B a) = if a = j then 1 else 0 := by
  have he : B a = ∑ b, B a b • (fun x => if b = x then (1:ℚ) else 0) := by
    ext x; simp [Finset.sum_apply]
  have hh := congrFun (congrArg B.equivFun he) j
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Module.Basis.equivFun_self] at hh
  rw [readCoord_apply]
  simpa only [entryDual,Function.comp_apply,map_sum,map_mul,apply_ite,map_one,map_zero,
    mul_comm] using congrArg (algebraMap ℚ K) hh.symm

theorem ordered_transfer (K : Type*) [Field K] [CharZero K] :
    LinearIndependent K (fun j => algebraMap ℚ K ∘ B j) ∧
    ∀ X : (∀ i, I i) → K, X = ∑ j, readCoord B j X • (algebraMap ℚ K ∘ B j) := by
  let f := fun j => algebraMap ℚ K ∘ B j
  have h (c : Fin (Fintype.card (∀ i, I i)) → K) (j) :
      readCoord B j (∑ a, c a • f a) = c j := by
    simp [f,map_sum,dual_eval]
  have hi : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    rw [← h c j,hc,map_zero]
  refine ⟨hi,fun X => ?_⟩
  have hx : X ∈ Submodule.span K (Set.range f) := by
    rw [hi.span_eq_top_of_card_eq_finrank' (by simp)]
    trivial
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  simp only [h]
  rfl

theorem readCoord_tail {X : (∀ i, I i) → K} {m : ℕ}
    (hx : X ∈ rationalSpan K (initial B m)) {j : Fin (Fintype.card (∀ i, I i))}
    (hj : m ≤ j.val) : readCoord B j X = 0 := by
  have hs : rationalSpan K (initial B m) ≤ LinearMap.ker (readCoord B j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
    have h : a.val < j.val := (Finset.mem_filter.mp ha).2.trans_le hj
    rw [SetLike.mem_coe,LinearMap.mem_ker,dual_eval,ite_eq_right (Fin.ne_of_val_ne h.ne)]
  exact hs hx

end InvariantTensorRank
