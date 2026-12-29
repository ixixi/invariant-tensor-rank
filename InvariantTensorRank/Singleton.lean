module

public import InvariantTensorRank.Incidence

@[expose] public section
noncomputable section
namespace InvariantTensorRank
namespace Requests

open Equiv Word Tensor
open scoped Classical

variable {K ι A : Type*} [Field K] [Fintype ι] [DecidableEq ι]
variable {M : Type} [Fintype M]
variable {I : ι → Type*} [∀ i, DecidableEq (I i)] {n : ℕ}
variable (p : ∀ i, Sym (I i) n) (z : ∀ i, I i)

def legal (g : M → ∀ i, I i) (f : M → Fin n) (x : ∀ i, Content (p i)) : Prop :=
  valid z g f ∧ matchesAt p z g f x

omit [DecidableEq ι] in
theorem incidence_sum (g : M → ∀ i, I i) (x : ∀ i, Content (p i)) :
    incidence p z K g x = ∑ f : M → Fin n, if legal p z g f x then 1 else 0 := by
  simp only [incidence, Finset.sum_apply]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases h : valid z g f <;> simp [legal,h,placed_test]

def target [DecidableEq A] (z c : A) (x : Fin n → A) : Finset (Fin n) :=
  Finset.univ.filter (fun a => c ≠ z → c = x a)

theorem target_card [DecidableEq A] (z c : A) (q : Sym A n) (x : Content q) :
    (target z c x.val).card = (target z c (rep q)).card := by
  obtain ⟨σ,hσ⟩ := perm_of_profile (x.property.trans (profile_rep q).symm)
  rw [← hσ]
  refine Finset.card_bij' (fun a _ => σ a) (fun a _ => σ.symm a)
    ?_ ?_ (by simp) (by simp)
  · intro a h; simpa [target] using h
  · intro a h; simpa [target] using h


def occupied (g : M → ∀ i, I i) (j : M) (i : ι) : Finset {a // a ≠ j} :=
  Finset.univ.filter fun a => g j i ≠ z i ∧ g a.val i = g j i

omit [Fintype ι] [DecidableEq ι] in
theorem legal_remove (g : M → ∀ i, I i) (j : M) (i : ι)
    (hj : ∀ k, g j k ≠ z k → k = i)
    (x : ∀ i, Content (p i)) (b : Fin n) (f : {a // a ≠ j} → Fin n) :
    legal p z g ((piSplitAt j (fun _ => Fin n)).symm (b,f)) x ↔
    legal p z (fun a : {a // a ≠ j} => g a.val) f x ∧
      b ∈ target (z i) (g j i) (x i).val \ (occupied z g j i).image f := by
  let F := (piSplitAt j (fun _ => Fin n)).symm (b,f)
  have he : F j = b := by simp [F,piSplitAt_symm_apply]
  have ht (a : {a // a ≠ j}) : F a.val = f a := by
    simp [F,piSplitAt_symm_apply,a.property]
  change legal p z g F x ↔ _
  rw [Finset.mem_sdiff]
  constructor
  · rintro ⟨h,hx⟩
    refine ⟨⟨fun a a' k hff ha ha' => Subtype.ext (h _ _ k ?_ ha ha'),?_⟩,?_,?_⟩
    · rwa [ht,ht]
    · intro a k ha; rw [← ht]; exact hx _ _ ha
    · apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, fun hn => he ▸ hx _ _ hn⟩
    · intro hocc
      obtain ⟨a,ha,e⟩ := Finset.mem_image.mp hocc
      obtain ⟨hn,heq⟩ := (Finset.mem_filter.mp ha).2
      exact a.property (h _ _ i ((ht a).trans (e.trans he.symm)) (heq ▸ hn) hn)
  · rintro ⟨⟨h,hx⟩,hb,ho⟩
    have hb' := (Finset.mem_filter.mp hb).2
    have hm : matchesAt p z g F x := by
      intro a k hk
      by_cases ha : a = j
      · subst a
        obtain rfl := hj k hk
        rw [he]; exact hb' hk
      rw [show F a = f ⟨a,ha⟩ from ht ⟨a,ha⟩]
      exact hx ⟨a,ha⟩ _ hk
    have hne (a : M) (ha : a ≠ j) (k : ι) (e : F a = F j)
        (h1 : g a k ≠ z k) (h2 : g j k ≠ z k) : False := by
      obtain rfl := hj k h2
      have hv : g a k = g j k := by rw [hm _ _ h1,hm _ _ h2,e]
      exact ho (Finset.mem_image.mpr ⟨⟨a,ha⟩,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,h2,hv⟩,(ht _).symm.trans (e.trans he)⟩)
    refine ⟨fun a a' k e h1 h2 => ?_,hm⟩
    by_cases ha : a = j
    · subst a
      by_cases ha' : a' = j
      · exact ha'.symm
      exact (hne _ ha' k e.symm h2 h1).elim
    by_cases ha' : a' = j
    · subst a'; exact (hne _ ha k e h1 h2).elim
    exact congrArg Subtype.val (h ⟨a,ha⟩ ⟨a',ha'⟩ k
      ((ht ⟨a,ha⟩).symm.trans (e.trans (ht ⟨a',ha'⟩))) h1 h2)

omit [Fintype ι] [DecidableEq ι] in
theorem available (g : M → ∀ i, I i) (j : M) (i : ι)
    (x : ∀ i, Content (p i)) (f : {a // a ≠ j} → Fin n)
    (h : legal p z (fun a : {a // a ≠ j} => g a.val) f x) :
    (target (z i) (g j i) (x i).val \ (occupied z g j i).image f).card =
      (target (z i) (g j i) (rep (p i))).card - (occupied z g j i).card := by
  have ht (a : {a // a ≠ j}) (ha : a ∈ occupied z g j i) :
      g a.val i ≠ z i ∧ g a.val i = g j i := by
    obtain ⟨hn,he⟩ := (Finset.mem_filter.mp ha).2
    exact ⟨he ▸ hn,he⟩
  have hs : (occupied z g j i).image f ⊆ target (z i) (g j i) (x i).val := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ =>
      (ht a ha).2.symm.trans (h.2 a i (ht a ha).1)⟩
  have hi : Set.InjOn f (occupied z g j i) := fun a ha b hb he =>
    h.1 a b i he (ht a ha).1 (ht b hb).1
  rw [Finset.card_sdiff_of_subset hs,Finset.card_image_iff.mpr hi,target_card _ _ _ (x i)]

omit [DecidableEq ι] in
theorem singleton (g : M → ∀ i, I i) (j : M) (i : ι) (hj : ∀ k, g j k ≠ z k → k = i) :
    incidence p z K g =
      (((target (z i) (g j i) (rep (p i))).card - (occupied z g j i).card : ℕ) : K) •
        incidence p z K (fun a : {a // a ≠ j} => g a.val) := by
  funext x
  rw [Pi.smul_apply,smul_eq_mul,incidence_sum,incidence_sum,
      ← Equiv.sum_comp (piSplitAt j (fun _ => Fin n)).symm,Fintype.sum_prod_type,
      Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr (by ext; simp) fun f _ => ?_
  have he (b : Fin n) := legal_remove p z g j i hj x b f
  by_cases h : legal p z (fun a : {a // a ≠ j} => g a.val) f x
  · simp only [he,h,true_and,ite_true,mul_one]
    rw [Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,available p z g j i x f h]
  simp [he,h]

def shared (g : M → ∀ i, I i) : Prop :=
  ∀ j i, ∃ k, g j k ≠ z k ∧ k ≠ i

omit [DecidableEq ι] in
theorem eliminate (K : Type*) [Field K] (W : Submodule K ((∀ i, Content (p i)) → K))
    {u : ℕ} (hw : ∀ (B : Type) [Fintype B], Fintype.card B ≤ u →
      ∀ g : B → ∀ i, I i, shared z g → incidence p z K g ∈ W)
    {M : Type} [Fintype M] (hM : Fintype.card M ≤ u) (g : M → ∀ i, I i) :
    incidence p z K g ∈ W := by
  by_cases h : shared z g
  · exact hw M hM g h
  unfold shared at h
  push Not at h
  obtain ⟨j,i,hj⟩ := h
  have hlt : Fintype.card {a // a ≠ j} < Fintype.card M := by
    have : Nonempty M := ⟨j⟩
    rw [Fintype.card_subtype_compl (fun a => a = j)]
    simp [Fintype.card_pos]
  rw [singleton p z g j i hj]
  exact W.smul_mem _ (eliminate K W hw (hlt.le.trans hM) (fun a => g a.val))
termination_by Fintype.card M
decreasing_by exact hlt

theorem shared_span [CharZero K] [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (W : Submodule K ((∀ i, Content (p i)) → K))
    {r : ℕ} (hw : ∀ (B : Type) [Fintype B], Fintype.card B ≤ ∑ i, 4 * Fintype.card (I i) * r →
      ∀ g : B → ∀ i, I i, shared z g → incidence p z K g ∈ W)
    {X : (∀ i, Content (p i)) → K} (h : contentInvariant p X) (hr : asymptoticRank X < 2^r) :
    X ∈ W :=
  incidence_span p z W (fun _ _ hB g => eliminate p z K W hw hB g) h hr

end Requests
end InvariantTensorRank
