module

public import InvariantTensorRank.Cancel

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Tensor Word Equiv
open scoped Classical

variable {ι J M D Q : Type} {n : ℕ} {I : ι → Type}
variable {p : ∀ i, Sym (I i) n} {z : ∀ i, I i} {g : J → ∀ i, I i} {l : J → ι}
variable {K : Type*} [Field K] {d : Q}
variable [Fintype ι] [Fintype J]

omit [Fintype ι] [Fintype J] in
theorem complete_le {m m' : (∀ i, I i) → ℕ} {e : Tickets m × D ↪ Fin n}
    {a : Tickets m' → Tag e} (h : complete (J := Tickets m) Sigma.fst Sigma.fst a) :
    m ≤ m' := by
  choose F hF hg using h
  have hi : Function.Injective F := fun j k he => Sum.inr.inj
    ((hF j).symm.trans ((congrArg a he).trans (hF k)))
  intro v
  have hf (j : Fin (m v)) : ∃ b : Fin (m' v), F ⟨v,j⟩ = ⟨v,b⟩ := by
    have he : (F ⟨v,j⟩).1 = v := hg _
    generalize F ⟨v,j⟩ = t at he ⊢
    rcases t with ⟨w,b⟩
    dsimp only at he
    subst w
    exact ⟨b,rfl⟩
  choose f hf using hf
  have hfi : Function.Injective f := by
    intro j k he
    have ht : F ⟨v,j⟩ = F ⟨v,k⟩ := by rw [hf,hf,he]
    simpa only [Sigma.mk.injEq,heq_eq_eq,true_and] using hi ht
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hfi

omit [Fintype ι] in
theorem complete_full {e : J × D ↪ Fin n} {a : J → Tag e} (h : complete g g a) :
    ∀ r, ∃ j, a r = Sum.inr j ∧ g r = g j := by
  choose F hF hg using h
  have hi : Function.Injective F := fun j k he => Sum.inr.inj
    ((hF j).symm.trans ((congrArg a he).trans (hF k)))
  intro r
  obtain ⟨j,rfl⟩ := Finite.surjective_of_injective hi r
  exact ⟨j,hF _,hg _⟩

variable {e : J × Place ι Q ↪ Fin n} {L : Layout p z g e} {a : J → Tag e}

theorem score_ne (hl : ∀ j, active z g j (l j)) (ha : complete g g a)
    {y : ι → J → Q} {b : ι → J → ι → Bool} (h : score L g l d K a y b ≠ 0) :
    b = (fun _ => topBit (active z g) l) ∧
      ∃ s, (fun i => view d (active z g) i s) = y := by
  unfold score at h
  split_ifs at h with hc
  · have hp (i j) : permitted d (active z g) l i j (y i j) (b i j) := by
      have h1 := Finset.prod_ne_zero_iff.mp
        (Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _)) j (Finset.mem_univ _)
      by_contra hn
      simp [atom,hn] at h1
    have he (j i k) (hi : active z g j i) (hk : active z g j k) :
        y i j = y k j ∧ b i j = b k j := by
      obtain ⟨r,hr,he⟩ := ha j
      exact Prod.mk.inj (hc.2 r j hr i k (by simpa only [active,he] using hi)
        (by simpa only [active,he] using hk))
    constructor
    · funext i j
      by_cases hi : active z g j i
      · funext k
        by_cases hk : ordinary (active z g) l j k
        · rw [(he j i k hi hk.1).2,(hp k j).2.1 hk]
          simp [topBit,hk]
        rw [(hp i j).2.2 k hk]
        simp [topBit,hk]
      exact ((hp i j).1 hi).2
    refine ⟨fun j => y (l j) j,?_⟩
    funext i j
    by_cases hi : active z g j i
    · exact (ite_eq_left hi).trans (he j _ _ (hl j) hi).1
    exact (ite_eq_right hi).trans ((hp i j).1 hi).1.symm
  contradiction

theorem complete_sum [DecidableEq ι] [Fintype Q] (K : Type*) [Field K] (d : Q)
    (hl : ∀ j, active z g j (l j)) (ha : complete g g a)
    (hc : compatible L g a) (y : ι → J → Q) :
    ∑ b, score L g l d K a y b = broadcast d (active z g) K y := by
  let b := fun (_ : ι) => topBit (active z g) l
  rw [Fintype.sum_eq_single b (fun _ hb => by
    by_contra hz; exact hb (score_ne hl ha hz).1)]
  rw [broadcast_value d _ (fun j => ⟨l j,hl j⟩)]
  split_ifs with he
  · obtain ⟨s,rfl⟩ := he
    let v := fun i => view d (active z g) i s
    have hu : agree z g (pack v b) a := by
      intro r j hj i k hi hk
      obtain ⟨j',hj',hg⟩ := complete_full ha r
      obtain rfl := Sum.inr.inj (hj'.symm.trans hj)
      have h1 : active z g j' i := by simpa only [active, hg] using hi
      have h2 : active z g j' k := by simpa only [active, hg] using hk
      simp only [v,pack,view,b,h1,h2,ite_true]
    change score _ _ _ _ _ _ v _ = _
    rw [score,ite_eq_left ⟨hc,hu⟩]
    exact Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ =>
      atom_top d (active z g) l K i j _ (fun hi => ite_eq_right hi)
  by_contra hz
  exact he (score_ne hl ha hz).2

end Requests
end InvariantTensorRank
