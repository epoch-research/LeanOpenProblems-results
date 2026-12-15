import Submission.Separate

/-!
# Projecting a family of matches whose gaps can vary

One chosen mate per base edge is essential. When the shorter gap is strictly
smaller than the longer gap, even that shorter gap is determined once the
longer gap, the base point and the left extension have been recovered.
-/
namespace Erdos478
noncomputable section
open Finset

lemma Cap.cover {α : Type*} {P : α → Prop} {n : ℕ} (h : Cap P n) :
    ∃ U : Finset α, ∀ x, P x → x ∈ U := by
  have hF : Set.Finite {x | P x} := by
    by_contra! hf
    obtain ⟨T,hT,hc⟩ := Set.Infinite.exists_subset_card_eq hf (n+1)
    have := h T (fun x hx => hT hx)
    omega
  exact ⟨hF.toFinset,fun x hx => hF.mem_toFinset.mpr hx⟩

namespace Shape
variable {K α : Type*} [Field K] [IsAlgClosed K] {p D N B J L : ℕ} [CharP K p]

/-- The parameters of the family come from a list of chosen extended pairs. -/
structure Family (K α : Type*) [Field K] (D N : ℕ) where
  a : α → Shape
  x : α → K
  y : α → K
  sz : ∀ t, (a t).ok D N
  hv : ∀ t, (a t).valid (x t) (y t)
  mate : ∀ t u, x t = x u → (a t).d = (a u).d → (a t).i = (a u).i → (a t).h = (a u).h
  inj : ∀ t u, x t = x u → (a t).d = (a u).d → (a t).i = (a u).i → (a t).k = (a u).k → t = u

namespace Family

def proj (F : Family K α D N) (t : α) : K × K := (F.x t,ratio (F.a t).par (F.x t) (F.y t))

variable (F : Family K α D N)

lemma count_sep (hp : D < p) (hN : D ≤ N) {H : Shape → Prop} (hH : Cap H L)
    (hs : ∀ t, H (F.a t)) :
    Cap (fun q : α × α => F.proj q.1 = F.proj q.2 ∧ separate K (F.a q.1) (F.a q.2))
      (L*L*(5*N*D^2)) := by
  let P := fun q : Shape × Shape => (H q.1 ∧ H q.2) ∧ separate K q.1 q.2 ∧ q.1.ok D N ∧ q.2.ok D N
  have hP : Cap P (L*L) := (hH.prod hH).of_imp fun q h => h.1
  refine Cap.split (fun q => (F.a q.1,F.a q.2)) hP
    (fun q h => ⟨⟨hs _,hs _⟩,h.2,F.sz _,F.sz _⟩) ?_
  rintro ⟨a,b⟩ ⟨_,hab,ha,hb⟩ S hS
  have he (t : S) : F.x t.val.1 = F.x t.val.2 := congrArg Prod.fst (hS t.val t.prop).1.1
  have hu (t : S) : F.a t.val.1 = a ∧ F.a t.val.2 = b := Prod.mk.inj (hS _ t.prop).2
  rw [← Fintype.card_coe]
  refine Win.bezout ha hb hN hp hab (fun t : S => F.x t.val.1)
    (fun t => F.y t.val.1) (fun t => F.y t.val.2) ?_ ?_
  · intro t u h _ _
    have h₁ := (hu t).1.trans (hu u).1.symm
    have h₂ := (hu t).2.trans (hu u).2.symm
    exact Subtype.ext (Prod.ext
      (F.inj _ _ h (congrArg d h₁) (congrArg i h₁) (congrArg k h₁))
      (F.inj _ _ ((he t).symm.trans (h.trans (he u))) (congrArg d h₂) (congrArg i h₂) (congrArg k h₂)))
  · intro t
    rw [← (hu t).1,← (hu t).2]
    refine ⟨F.hv _,by rw [he t];exact F.hv _,?_⟩
    have hc := congrArg Prod.snd (hS _ t.prop).1.1
    simp only [proj,← he t] at hc
    exact hc

variable [Fintype α]

theorem project (hp : D < p) (hN : D ≤ N) {H : Shape → Prop} (hH : Cap H L)
    (hs : ∀ t, H (F.a t)) {Q : K × K → Prop} (hQ : Cap Q B) (hq : ∀ t, Q (F.proj t))
    (hj : ∀ t, Cap (fun u => F.proj t = F.proj u ∧ ¬separate K (F.a t) (F.a u)) J) :
    Fintype.card α ^ 2 ≤ B * (Fintype.card α * J + L*L*(5*N*D^2)) := by
  classical
  have hI : #(univ.image F.proj) ≤ B := by
    apply hQ
    intro q hq'
    obtain ⟨t,_,rfl⟩ := mem_image.mp hq'
    exact hq t
  have hc : Cap (fun q : α × α => F.proj q.1 = F.proj q.2 ∧ ¬separate K (F.a q.1) (F.a q.2))
      (Fintype.card α * J) := by
    rw [← card_univ]
    refine Cap.split Prod.fst (Cap.mem univ) (fun _ _ => mem_univ _) ?_
    intro t _
    refine Cap.inj Prod.snd (hj t) (fun q h => ?_)
      (fun _ _ h h' e => Prod.ext (h.2.trans h'.2.symm) e)
    rw [←h.2]; exact h.1
  rw [←card_univ]
  refine (collision_sq univ F.proj).trans (Nat.mul_le_mul hI ?_)
  rw [card_univ]
  apply hc.disj (F.count_sep hp hN hH hs)
  intro q h
  have he := (mem_coll.mp h).2.2
  by_cases h' : separate K (F.a q.1) (F.a q.2)
  · exact .inr ⟨he,h'⟩
  · exact .inl ⟨he,h'⟩

theorem strict (hp : D < p) (hN : D ≤ N) (hp' : D^4*N^2 ≤ p)
    (hs : ∀ t, (F.a t).h < (F.a t).d) {Q : K × K → Prop} (hQ : Cap Q B) (hq : ∀ t, Q (F.proj t)) :
    Fintype.card α ^ 2 ≤ B * (Fintype.card α + 5*N^5*D^6) := by
  have hH : Cap (ok D N) (D*D*(N*N)) := by
    refine Cap.inj (fun a => ((a.d-1,a.h-1),(a.i,a.k)))
      (((Cap.lt D).prod (Cap.lt D)).prod ((Cap.lt N).prod (Cap.lt N))) ?_ ?_
    · intro a ha; unfold ok at ha; simp only; omega
    · rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ ha hb h
      simp only [ok,Prod.mk.injEq] at *
      congr <;> omega
  have hj (t : α) : Cap (fun u => F.proj t = F.proj u ∧ ¬separate K (F.a t) (F.a u)) 1 := by
    refine Cap.unique ?_
    have ht (u : α) (hu : F.proj t = F.proj u ∧ ¬separate K (F.a t) (F.a u)) : t = u := by
      have h : compatible (F.a t) (F.a u) := by
        by_contra hn
        exact hu.2 (separate_strict (F.sz t) (F.sz u) hp hp' (hs _) (hs _) hn)
      obtain ⟨hd,hi⟩ := compatible_base (F.sz t) (F.sz u) h
      have hx := congrArg Prod.fst hu.1
      have hh := F.mate t u hx hd hi
      apply F.inj t u hx hd hi
      have he := h.1
      simp only [order,pole,hh,hd,hi] at he
      have h₁ := Nat.eq_of_mul_eq_mul_right (F.sz u).1 he
      exact Nat.eq_of_mul_eq_mul_left (lt_trans (F.sz u).1 (hs u)) (Nat.add_left_cancel h₁)
    exact fun u v hu hv => (ht u hu).symm.trans (ht v hv)
  convert F.project hp hN hH F.sz hQ hq hj using 1
  ring

theorem tied (hp : D < p) (hN : D ≤ N) (hp' : N*N ≤ p) {r : ℕ}
    (hr : 0 < r) (hr' : r ≤ D) (hs : ∀ t, (F.a t).h = r ∧ (F.a t).d = r)
    {Q : K × K → Prop} (hQ : Cap Q B) (hq : ∀ t, Q (F.proj t)) :
    Fintype.card α ^ 2 ≤ B * (Fintype.card α * D^2 + 5*N^5*D^2) := by
  have hH : Cap (fun a : Shape => a.h = r ∧ a.d = r ∧ parameter r N a.par) (N*N) := by
    refine Cap.inj Shape.par (cap_parameter _ _) (fun _ h => h.2.2) ?_
    rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ ha hb h
    simp only [par,Prod.mk.injEq] at *
    congr <;> grind
  have hP (t : α) : parameter r N (F.a t).par := by
    have ht := F.sz t
    have := Nat.le_self_pow (by decide : 2 ≠ 0) D
    exact ⟨ht.2.2.2.1,by have := ht.2.2.2.2.2; unfold par;dsimp;omega,ht.2.2.2.2.1⟩
  rw [show 5*N^5*D^2 = N*N*(N*N)*(5*N*D^2) by ring]
  refine F.project hp hN hH (fun t => ⟨(hs t).1,(hs t).2,hP _⟩) hQ hq ?_
  have : NeZero (r:K) := ⟨char_small hr (hr'.trans_lt hp)⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K r
  intro t
  have hv (u : α) {x y : K} (h : (F.a u).valid x y) : curve r r (F.a u).i x y := by
    unfold valid at h
    rwa [(hs u).1,(hs u).2] at h
  refine Cap.inj (fun u => (F.a u).par)
    ((cap_related hζ hr le_rfl (hr'.trans_lt hp) hp' (F.a t).par).mono
      (by rw [sq];gcongr)) ?_ ?_
  · intro u hu
    refine ⟨hP _,?_⟩
    by_contra hn
    obtain ⟨T,hT⟩ := (cap_touches hζ hr le_rfl (hr'.trans hN) (hP t) (hP u) hn).cover
    apply hu.2
    refine ⟨T,?_⟩
    rintro x ⟨y,z,ha,hb,he⟩
    exact hT x ⟨_,_,hv t ha,hv u hb,he⟩
  · intro u v hu hv h
    have h₁ := congrArg Prod.fst (hu.1.symm.trans hv.1)
    exact F.inj u v h₁ ((hs u).2.trans (hs v).2.symm) (Prod.mk.inj h).1 (Prod.mk.inj h).2

end Family
end Shape
end
end Erdos478
