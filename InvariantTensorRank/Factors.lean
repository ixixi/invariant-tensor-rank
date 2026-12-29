module

public import InvariantTensorRank.Short
public import Mathlib.Data.Fintype.Perm

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests
open Tensor Word Equiv
open scoped Classical

variable {ι Q : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {I : ι → Type}
variable [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
variable {p : ∀ i, Sym (I i) n} {z : ∀ i, I i}
variable {m : (∀ i, I i) → ℕ} {e : Tickets m × Place ι Q ↪ Fin n}
variable (L : Layout p z (J := Tickets m) Sigma.fst e)

theorem count_complete :
    (Finset.univ.filter fun a : Tickets m → Tag e =>
      complete (J := Tickets m) Sigma.fst Sigma.fst a ∧ compatible L Sigma.fst a).card =
      ∏ v, (m v).factorial := by
  let S := Finset.univ.filter fun a : Tickets m → Tag e =>
    complete (J := Tickets m) Sigma.fst Sigma.fst a ∧ compatible L Sigma.fst a
  let A := ∀ v, Perm (Fin (m v))
  let F : A → S := fun σ => ⟨Sum.inr ∘ sigmaCongrRight σ,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,by
      intro j
      obtain ⟨v,t⟩ := j
      exact ⟨⟨v,(σ v).symm t⟩,by simp,rfl⟩,
      fun _ _ _ he _ _ => (sigmaCongrRight σ).injective (Sum.inr.inj he),
      fun _ _ _ => rfl⟩⟩
  have hi : Function.Injective F := by
    intro σ τ h
    funext v
    apply Equiv.ext
    intro a
    have he : (⟨v,σ v a⟩ : Tickets m) = ⟨v,τ v a⟩ :=
      Sum.inr.inj (congrFun (congrArg Subtype.val h) ⟨v,a⟩)
    simpa only [Sigma.mk.injEq,heq_eq_eq,true_and] using he
  have hs : Function.Surjective F := by
    intro a
    have hc := (Finset.mem_filter.mp a.property).2.1
    have hf (v) (x : Fin (m v)) : ∃ y : Fin (m v), a.val ⟨v,x⟩ = Sum.inr ⟨v,y⟩ := by
      obtain ⟨⟨w,b⟩,ha,he⟩ := complete_full hc ⟨v,x⟩
      change v = w at he
      subst w
      exact ⟨b,ha⟩
    choose f hf using hf
    have hsur (v) : Function.Surjective (f v) := by
      intro t
      obtain ⟨⟨w,b⟩,ha,he⟩ := hc ⟨v,t⟩
      change w = v at he
      subst w
      refine ⟨b,?_⟩
      simpa only [Sigma.mk.injEq,heq_eq_eq,true_and] using Sum.inr.inj ((hf _ _).symm.trans ha)
    let σ := fun v => Equiv.ofBijective (f v) ⟨(Finite.injective_iff_surjective).mpr (hsur v),hsur v⟩
    exact ⟨σ,Subtype.ext (funext fun j => (hf j.1 j.2).symm)⟩
  have h := Fintype.card_congr (Equiv.ofBijective F ⟨hi,hs⟩)
  simpa only [A,Fintype.card_coe,Fintype.card_pi,Fintype.card_perm,Fintype.card_fin]
    using h.symm

variable [Nonempty ι] [Fintype Q] (l : Tickets m → ι) (d : Q) (K : Type*) [Field K] [CharZero K]

theorem extract_factor (hg : shared z (M := Tickets m) Sigma.fst)
    (hl : ∀ j : Tickets m, active z Sigma.fst j (l j)) :
    extract L l d K (diagram p z K m) =
      ((∏ v, (m v).factorial : ℕ) : K) • broadcast d (active z (M := Tickets m) Sigma.fst) K := by
  have h := extract_tag_count L l d K hg hl
  unfold diagram
  refine h.trans ?_
  rw [← count_complete L]
  apply congrArg (fun b : ℕ => (b:K) • broadcast d (active z (M := Tickets m) Sigma.fst) K)
  apply congrArg Finset.card
  ext a
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

end Requests
end InvariantTensorRank
