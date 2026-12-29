module

public import InvariantTensorRank.Singleton

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests

open Equiv Word Tensor
open scoped Classical

variable {K : Type*} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {M B : Type} [Fintype M] [Fintype B]
variable {I : ι → Type} [∀ i, DecidableEq (I i)] {n : ℕ}
variable (p : ∀ i, Sym (I i) n) (z : ∀ i, I i)

omit [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (I i)] [Fintype M] [Fintype B] in
theorem legal_reindex (e : M ≃ B) (g : B → ∀ i, I i) (f : B → Fin n)
    (x : ∀ i, Content (p i)) :
    legal p z (g ∘ e) (f ∘ e) x ↔ legal p z g f x := by
  constructor
  · rintro ⟨hv,hm⟩
    constructor
    · intro a b i
      obtain ⟨j,rfl⟩ := e.surjective a
      obtain ⟨k,rfl⟩ := e.surjective b
      exact fun he ha hb => congrArg e (hv j k i he ha hb)
    · intro a i
      obtain ⟨j,rfl⟩ := e.surjective a
      exact hm j i
  · rintro ⟨hv,hm⟩
    exact ⟨fun j k i he ha hb => e.injective (hv _ _ i he ha hb),fun j => hm (e j)⟩

omit [DecidableEq ι] in
theorem reindex (e : M ≃ B) (g : B → ∀ i, I i) :
    incidence p z K (g ∘ e) = incidence p z K g := by
  funext x
  rw [incidence_sum,incidence_sum]
  symm
  refine Fintype.sum_equiv (e.symm.arrowCongr (Equiv.refl (Fin n))) _ _ fun f => ?_
  exact if_congr (legal_reindex p z e g f x).symm rfl rfl

abbrev Tickets {Γ : Type} (m : Γ → ℕ) := Σ a, Fin (m a)

theorem ticket_count {Γ : Type} [Fintype Γ] (m : Γ → ℕ) :
    Fintype.card (Tickets m) = ∑ a, m a := by simp [Tickets,Fintype.card_sigma]

theorem ticket_equiv {Γ : Type} [DecidableEq Γ] (g : B → Γ) :
    ∃ (m : Γ → ℕ) (e : Tickets m ≃ B), g ∘ e = Sigma.fst := by
  let m := fun a => Fintype.card {j // g j = a}
  let e := fun a => (Fintype.equivFin {j // g j = a}).symm
  refine ⟨m,(sigmaCongrRight e).trans (sigmaFiberEquiv g),?_⟩
  funext j
  exact (e j.1 j.2).property

variable [∀ i, Fintype (I i)]

def diagram (K : Type*) [Field K] (m : (∀ i, I i) → ℕ) :=
  incidence p z K (M := Tickets m) Sigma.fst

def feasible (m : (∀ i, I i) → ℕ) : Prop :=
  ∃ x f, legal p z (M := Tickets m) Sigma.fst f x

omit [Fintype M] [Fintype B] [DecidableEq ι] [Fintype ι] [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] in
theorem shared_reindex (e : M ≃ B) {g : B → ∀ i, I i} (h : shared z g) :
    shared z (g ∘ e) := fun j => h (e j)

theorem feasible_of_ne {m : (∀ i, I i) → ℕ} (h : diagram p z K m ≠ 0) :
    feasible p z m := by
  by_contra hn
  apply h
  funext x
  rw [diagram,incidence_sum]
  exact Finset.sum_eq_zero fun f _ => ite_eq_right (fun h => hn ⟨_,f,h⟩)

def eligible (u : ℕ) (m : (∀ i, I i) → ℕ) : Prop :=
  (∑ a, m a) ≤ u ∧ shared z (M := Tickets m) Sigma.fst ∧ feasible p z m

omit [∀ i, DecidableEq (I i)] in
theorem finite_eligible (u : ℕ) :
    Set.Finite {m | eligible p z u m} := by
  refine (Set.finite_range (fun v : (∀ i, I i) → Fin (u+1) => fun a => (v a).val)).subset ?_
  intro m hm
  have h (a : ∀ i, I i) : m a ≤ u :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans hm.1
  exact ⟨fun a => ⟨_,Nat.lt_succ_of_le (h a)⟩,rfl⟩

theorem expansion [CharZero K] [∀ i, Nonempty (I i)]
    {X : (∀ i, Content (p i)) → K} (h : contentInvariant p X) {r : ℕ}
    (hr : asymptoticRank X < 2^r) :
    ∃ (s : Finset ((∀ i, I i) → ℕ)) (c : ((∀ i, I i) → ℕ) → K),
      (∀ m ∈ s, eligible p z (∑ i, 4 * Fintype.card (I i) * r) m ∧ c m ≠ 0) ∧
      X = ∑ m ∈ s, c m • diagram p z K m := by
  let u := ∑ i, 4 * Fintype.card (I i) * r
  let T := {m | eligible p z u m}
  have : Fintype T := (finite_eligible p z u).fintype
  let D := fun m : T => diagram p z K m.val
  let W := Submodule.span K (Set.range D)
  have hx : X ∈ W := by
    apply shared_span p z W _ h hr
    intro B _ hB g hg
    obtain ⟨m,e,he⟩ := ticket_equiv g
    have hd : incidence p z K g = diagram p z K m := by
      rw [← reindex p z e g,he]; rfl
    rw [hd]
    by_cases hz : diagram p z K m = 0
    · rw [hz]; exact W.zero_mem
    have hm : eligible p z u m := by
      have hs := shared_reindex z e hg
      rw [he] at hs
      exact ⟨by rw [← ticket_count,Fintype.card_congr e]; exact hB,hs,
        feasible_of_ne p z hz⟩
    exact Submodule.subset_span ⟨⟨m,hm⟩,rfl⟩
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
  let c := fun m => if h : m ∈ T then b ⟨m,h⟩ else 0
  let S := Finset.univ.image (fun m : T => m.val)
  refine ⟨S.filter (fun m => c m ≠ 0), c, ?_, ?_⟩
  · intro m hm
    obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hm
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨a.property,hn⟩
  rw [Finset.sum_filter]
  have he (m) : (if c m ≠ 0 then c m • diagram p z K m else 0) = c m • diagram p z K m := by
    by_cases h : c m = 0 <;> simp [h]
  simp only [he,S,Finset.sum_image Subtype.val_injective.injOn]
  simpa [c,D] using hb.symm

end Requests
end InvariantTensorRank
