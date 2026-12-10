import Submission.E713.WordLift
import Submission.E713.WordProb

/-! # Cross collisions at three fixed roots

First expose an arbitrary labeled cycle. A state of an independent cycle
can hit a specified label in at most one way, and a witness can hit it only
if the incident state lands in its neighborhood. No terminal fiber is bounded.
-/
namespace E713.Word
open Finset SimpleGraph Round Shadow
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [Nonempty V] {G : SimpleGraph V} {D : Steiner V}

lemma off_hit (hs : Cert G D) {d : ℕ} (hd : ∀ a, G.degree a ≤ d) (h : Roots V) (z : V) (v : Off) :
    prob (fun s ↦ Valid D (walk D h s) ∧ z = label G D (walk D h s) (offSlot v)) ≤
      (1+(d:ℝ))/size V := by
  have confine (i : Fin 4) (S : Finset V) (cap : (S.card : ℝ) ≤ 1+d) (P : V → Prop)
      (hit : ∀ s, P s → walk D h s i ∈ S) : prob P ≤ (1+(d:ℝ))/size V := by
    calc prob P ≤ prob (fun s ↦ permAt D h i s ∈ S) := prob_mono hit
         _ = prob (fun a ↦ a ∈ S) := prob_equiv (permAt D h i) _
         _ = (S.card : ℝ)/size V := av_mem _
         _ ≤ _ := by gcongr
  cases v with
  | inl i =>
    apply confine i {z} (by simp) _
    rintro s ⟨_,he⟩; exact mem_singleton.mpr he.symm
  | inr v =>
    apply confine v.1 (G.neighborFinset z) (by rw [G.card_neighborFinset_eq_degree]; exact_mod_cast (hd z).trans (Nat.le_add_left d 1)) _
    rintro s ⟨hv,he⟩
    obtain ⟨c,hc⟩ := hv v.1
    rw [he]; exact (G.mem_neighborFinset ..).mpr (((witness_spec G D hs hc).2 v.2).1)

lemma cross_at (hs : Cert G D) {d : ℕ} (hd : ∀ a, G.degree a ≤ d) (h : Roots V) (x : States V) :
    prob (fun s ↦ Valid D (walk D h s) ∧ Clash G D x (walk D h s)) ≤ 192*((1+(d:ℝ))/size V) := by
  let P (p : Slot × Off) (s : V) := Valid D (walk D h s) ∧ label G D x p.1 = label G D (walk D h s) (offSlot p.2)
  have hit (s) (hs : Valid D (walk D h s) ∧ Clash G D x (walk D h s)) : ∃ i, P i s := by
    obtain ⟨hv,u,v,he⟩ := hs; exact ⟨(u,v),hv,he⟩
  have hh := prob_cover P hit (fun p ↦ off_hit hs hd h (label G D x p.1) p.2)
  simpa [size,Slot,LocalSlot,Off] using hh

abbrev Paired (V : Type*) := Roots V × (V × V)

def swapStarts : Paired V ≃ Paired V := (Equiv.refl _).prodCongr (Equiv.prodComm _ _)

def Blocked (p : Paired V) := Valid D (walk D p.1 p.2.2) ∧ Clash G D (walk D p.1 p.2.1) (walk D p.1 p.2.2)

lemma blocked_bound (hs : Cert G D) {d : ℕ} (hd : ∀ a, G.degree a ≤ d) :
    prob (Blocked (G := G) (D := D)) ≤ 192*((1+(d:ℝ))/size V) := by
  rw [prob_prod]; apply av_bound; intro h; rw [prob_prod]; apply av_bound; intro a
  exact cross_at hs hd h (walk D h a)

lemma first_marginal (P : Sample V → Prop) : prob (fun p : Paired V ↦ P (p.1,p.2.1)) = prob P := by
  rw [prob_prod,prob_prod P]; apply av_congr; intro h; rw [prob_prod]; simp only [prob,av_const]

end
end E713.Word
