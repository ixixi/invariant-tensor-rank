module

public import InvariantTensorRank.Multiplicity
public import InvariantTensorRank.Bundle

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Tensor Equiv
open scoped Classical

variable {K Q ι M : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable [Fintype M] [Fintype Q]
variable (d : Q) (w : M → ι → Prop)

def view (i : ι) (y : M → Q) (j : M) : Q := if w j i then y j else d

/-- Each ticket carries a separate index. Participants see that index,
and every other leg has a fixed dummy coordinate. -/
def broadcast (K : Type*) [Field K] (x : ι → M → Q) : K :=
  ∑ y : M → Q, if (fun i => view d w i y) = x then 1 else 0

theorem broadcast_map {I : ι → Type*} (F : ∀ i, I i → (M → Q) → K)
    (x : ∀ i, I i) :
    localMap (broadcast d w K) F x =
      ∑ y : M → Q, ∏ i, F i (x i) (view d w i y) := by
  simp only [localMap,broadcast,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_eq_single (fun i => view d w i y)]
  · simp
  intro a ha
  simp [Ne.symm ha]

theorem broadcast_samples (i : ι)
    (h : ∀ j, ∃ k, w j k ∧ k ≠ i) (y : M → Q) (t : M → Q) :
    row (broadcast d w K) i (fun k => view d w k y) t =
      if view d w i y = t then 1 else 0 := by
  unfold row broadcast
  rw [Fintype.sum_eq_single y]
  · have he : ((fun k => view d w k y) = Function.update (fun k => view d w k y) i t) ↔
        view d w i y = t := by
      constructor
      · intro he
        simpa only [Function.update_self] using congrFun he i
      · rintro rfl; rw [Function.update_eq_self]
    exact if_congr he rfl rfl
  intro b hb
  apply ite_eq_right
  intro e
  apply hb
  funext j
  obtain ⟨k,hk,hki⟩ := h j
  have hh := congrFun (congrFun e k) j
  simpa only [Function.update_of_ne hki,view,hk,ite_true] using hh

theorem broadcast_lower [DecidableEq M] (K : Type*) [Field K] (i : ι)
    (h : ∀ j, ∃ k, w j k ∧ k ≠ i) :
    ((Fintype.card Q : ℝ) ^ Fintype.card {j // w j i}) ≤ asymptoticRank (broadcast d w K) := by
  let lift := fun (b : {j // w j i} → Q) j => if h : w j i then b ⟨j,h⟩ else d
  let x := fun b => view d w i (lift b)
  have hi : Function.Injective x := by
    intro b c he
    funext j
    have hx := congrFun he j.val
    simpa [x,view,lift,j.property] using hx
  let X := broadcast d w K
  let f := fun b => row X i (fun k => view d w k (lift b))
  have hf : ∀ b, f b ∈ rows X i := fun _ => Submodule.subset_span ⟨_,rfl⟩
  have he (b c) : f b (x c) = if c = b then 1 else 0 := by
    rw [show f b = row (broadcast d w K) i (fun k => view d w k (lift b)) from rfl,
      broadcast_samples d w i h]
    exact if_congr (hi.eq_iff.trans eq_comm) rfl rfl
  have hh := cardinal_of_samples (rows X i) x f hf he
  rw [Fintype.card_fun] at hh
  exact le_trans (by exact_mod_cast hh) (rows_asymptotic X i)

end Requests
end InvariantTensorRank
