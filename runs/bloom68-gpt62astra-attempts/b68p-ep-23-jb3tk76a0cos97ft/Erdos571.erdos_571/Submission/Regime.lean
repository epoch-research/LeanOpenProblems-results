import Submission.Chain

namespace E571
open Filter SimpleGraph Finset
open Chain Chain.Piece

structure World (K : ℕ) where
  n : ℕ
  d : ℕ
  H : Host n
  hn : 0 < n
  reg : H.Regular d K

namespace World
instance {K : ℕ} (w : World K) : Nonempty (Fin w.n) := ⟨⟨0,w.hn⟩⟩
def pace {K : ℕ} (P B : ℕ) (w : World K) := w.d^B / w.n^P
def large (P B K : ℕ) : Filter (World K) := comap (pace P B) atTop
lemma eventually_pace (P B K C : ℕ) : ∀ᶠ w : World K in large P B K, C ≤ pace P B w :=
  (tendsto_comap.eventually (eventually_ge_atTop C))
lemma eventually_big (P B K C : ℕ) : ∀ᶠ w : World K in large P B K, C*w.n^P < w.d^B := by
  filter_upwards [eventually_pace P B K (C+1)] with w hw
  have := (Nat.le_div_iff_mul_le (Nat.pow_pos w.hn)).mp hw
  rw [Nat.add_mul,Nat.one_mul] at this
  have := Nat.pow_pos (n := P) w.hn
  omega
lemma eventually_degree (P B K m : ℕ) : ∀ᶠ w : World K in large P B K, m ≤ w.d := by
  filter_upwards [eventually_big P B K (m^B)] with w h
  by_contra! he
  have h₁ := Nat.pow_le_pow_left he.le B
  have h₂ : m^B ≤ m^B * w.n^P := Nat.le_mul_of_pos_right _ (Nat.pow_pos w.hn)
  omega
end World

abbrev Goal := ∀ {n : ℕ}, Host n → Prop

def MonotoneGoal (Q : Goal) : Prop := ∀ {n m : ℕ} {G : Host n} {H : Host m}
  (f : G.G.Copy H.G), (∀ x, H.side (f x) = G.side x) → Q G → Q H

theorem monotone_occurs (F : Chain.Word) (b : Bool) (t : ℕ) : MonotoneGoal (fun H => F.Occurs H b t) := by
  intro n m G H f hf; rintro ⟨g,hg⟩
  exact ⟨f.comp g,fun v => (hf _).trans (hg v)⟩

theorem MonotoneGoal.or {Q Q' : Goal} (a : MonotoneGoal Q) (b : MonotoneGoal Q') :
    MonotoneGoal (fun H => Q H ∨ Q' H) := fun f h => Or.imp (a f h) (b f h)

lemma forces_mono {P B : ℕ} {Q Q' : Goal} (h : Forces P B Q) (imp : ∀ {n} {H : Host n}, Q H → Q' H) : Forces P B Q' := by
  intro K; obtain ⟨C,hC⟩ := h K; exact ⟨C,fun n d H hn r b => imp (hC n d H hn r b)⟩
lemma eventually_of_forces {P B K : ℕ} {Q : Goal} (h : Forces P B Q) : ∀ᶠ w : World K in World.large P B K, Q w.H := by
  obtain ⟨C,hC⟩ := h K
  filter_upwards [World.eventually_big P B K C] with w hw using hC _ _ _ w.hn w.reg hw
lemma forces_of_eventually {P B : ℕ} {Q : Goal} (h : ∀ K, ∀ᶠ w : World K in World.large P B K, Q w.H) : Forces P B Q := by
  intro K
  obtain ⟨C,hC⟩ := eventually_atTop.mp (eventually_comap.mp (h K))
  refine ⟨C,fun n d H hn hr hd => ?_⟩
  let w : World K := ⟨n,d,H,hn,hr⟩
  exact hC _ ((Nat.le_div_iff_mul_le (Nat.pow_pos hn)).mpr hd.le) w rfl

open scoped Classical in
def AtGuard (F : Chain.Word) (b : Bool) (i q L budget d : ℕ) {n : ℕ} (H : Host n) (v : Fin n) : Prop :=
  ∀ Y : Finset (Fin n), Y ⊆ H.G.neighborFinset v → d ≤ L * Y.card → ∀ X : Finset (Fin n), X.card ≤ budget → v ∉ X →
    ∃ f : Placement H.G F.shape F.k (Permanent F.k) q,
      f.Oriented (H := H) b ∧ f.get (none,.guard i) = v ∧
      (∀ j : Fin q, f.get (some j,.core i) ∈ Y) ∧
      ∀ p, Live F.shape F.k (Permanent F.k) p → f.get p ∉ X

def Prepared (P B K : ℕ) (out : Goal) (F : Chain.Word) (b : Bool) (i : ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → ∀ L budget loss : ℕ,
    ∀ᶠ w : World K in World.large P B K, ¬out w.H →
       ∃ E : Finset (Fin w.n), loss * E.card ≤ w.n ∧ ∀ v ∉ E,
          w.H.side v = side F.k b (.guard i) → AtGuard F b i q L budget w.d w.H v

/-- Smaller targets can be used at any retained core. -/
def ReadyBelow (P B K : ℕ) (out : Goal) (W : Chain.Word) (b : Bool) : Prop :=
  ∀ (F : Chain.Word), F.k = W.k → F.measure < W.measure → F.Eligible P B →
    ∀ i : ℕ, F.start ≤ i → i < F.stop → Prepared P B K out F b i

end E571
