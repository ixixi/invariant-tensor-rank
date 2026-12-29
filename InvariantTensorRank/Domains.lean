module

public import InvariantTensorRank.GraphBound

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Tensor Word Equiv
open scoped Classical

variable {ι J D : Type} {n : ℕ}
variable {I : ι → Type}
variable (p : ∀ i, Sym (I i) n) (z : ∀ i, I i) (g : J → ∀ i, I i) (e : J × D ↪ Fin n)

theorem frequent [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)] [∀ i, DecidableEq (I i)] :
    ∃ z : ∀ i, I i, ∀ i (x : Content (p i)),
      n / Fintype.card (I i) ≤ (Finset.univ.filter fun a => x.val a = z i).card := by
  choose z hz using fun i => Fintype.exists_le_card_fiber_of_mul_le_card
    (rep (p i)) (n := n / Fintype.card (I i)) (by rw [Fintype.card_fin];exact Nat.mul_div_le _ _)
  refine ⟨z,fun i x => ?_⟩
  obtain ⟨σ,hσ⟩ := perm_of_profile (x.property.trans (profile_rep _).symm)
  rw [← hσ]
  refine (hz i).trans (le_of_eq ?_)
  exact Finset.card_bij' (fun a _ => σ.symm a) (fun a _ => σ a)
    (fun a h => by simpa using h) (fun a h => by simpa using h) (by simp) (by simp)

abbrev Exterior := {a : Fin n // a ∉ Set.range e}

structure Layout where
  word : ∀ i, (J → D) → Content (p i)
  ref : ∀ i, Exterior e → I i
  inside : ∀ i y j d, (word i y).val (e (j,d)) = if d = y j then g j i else z i
  outside : ∀ i y (a : Exterior e), (word i y).val a.val = ref i a

def sigmaCompat (σ : J → Perm D) : Perm (J × D) :=
    ⟨fun a => (a.1,σ a.1 a.2),fun a => (a.1,(σ a.1).symm a.2),
      fun _ => by simp,fun _ => by simp⟩

def shift (d : D) (y : J → D) : Perm (Fin n) :=
  (sigmaCompat (fun j => swap d (y j))).extendDomain (ofInjective e e.injective)

theorem shift_apply (d : D) (y : J → D) (j : J) (b : D) :
    shift e d y (e (j,b)) = e (j,swap d (y j) b) :=
  Perm.extendDomain_apply_image _ (ofInjective e e.injective) (j,b)

theorem shift_outside (d : D) (y : J → D) (a : Exterior e) :
    shift e d y a.val = a.val :=
  Perm.extendDomain_apply_not_subtype _ _ a.property

variable [Fintype J] [Fintype D]

theorem allocate [∀ i, DecidableEq (I i)]
    {x : ∀ i, Content (p i)} {f : J → Fin n} (h : legal p z g f x)
    (hc : ∀ i, Fintype.card (J × D) ≤ (Finset.univ.filter fun a => (x i).val a = z i).card)
    (d : D) : Nonempty (Layout p z g e) := by
  let Z := fun i => Classical.choice (Function.Embedding.nonempty_of_card_le
    (show Fintype.card (J × D) ≤ Fintype.card {a // (x i).val a = z i} by
      rw [Fintype.card_subtype]; exact hc i))
  let used := fun i (a : J × D) => a.2 = d ∧ g a.1 i ≠ z i
  let F := fun i (a : J × D) => if used i a then f a.1 else (Z i a).val
  have hF (i) (a : J × D) :
      (x i).val (F i a) = if used i a then g a.1 i else z i := by
    unfold F
    split_ifs with ha
    · exact (h.2 _ _ ha.2).symm
    · exact (Z i a).property
  have hi (i) : Function.Injective (F i) := by
    intro a b he
    have hh := congrArg (x i).val he
    rw [hF,hF] at hh
    unfold F at he
    by_cases ha : used i a <;> by_cases hb : used i b <;> simp only [ha,hb,ite_true,ite_false] at he hh
    · exact Prod.ext (h.1 _ _ i he ha.2 hb.2) (ha.1.trans hb.1.symm)
    · exact (ha.2 hh).elim
    · exact (hb.2 hh.symm).elim
    · exact (Z i).injective (Subtype.ext he)
  choose σ hσ using fun i => Perm.exists_extending_pair e (F i) e.injective (hi i)
  refine ⟨⟨fun i y => act _ (shift e d y) (act _ (σ i) (x i)),
    fun i a => (x i).val (σ i a.val),fun i y j b => ?_,fun i y a => ?_⟩⟩
  · change (x i).val (σ i (shift e d y (e (j,b)))) = _
    rw [shift_apply,hσ,hF]
    have he : swap d (y j) b = d ↔ b = y j := by
      rw [← (swap d (y j)).injective.eq_iff (a := b) (b := y j),swap_apply_right]
    simp only [used,he]
    split_ifs <;> simp_all
  · change (x i).val (σ i (shift e d y a.val)) = _
    rw [shift_outside]

end Requests
end InvariantTensorRank
