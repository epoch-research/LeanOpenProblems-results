import Submission.HNLocal.StencilFormula

/-! Lean-only finite refutation of the 49-site f54 stencil. Colors at two
adjacent rim sites can be renamed. Thereafter we branch on one color (two
at rim sites); each choice forbids its colors at neighboring sites. -/
namespace HNLocal.Stencil.Compact49

set_option maxHeartbeats 8000000
set_option maxRecDepth 32000

/-- Each site gets five consecutive bits. The row sets all five bits at
neighbors. This acceleration table is validated against `Edge` below. -/
private def rows49 : Array Nat := #[
  0x1f0001f07c00,
  0x3e00001ff8000,
  0xf80000000007fe0f801f,
  0x3e00000000000f83e007fe0,
  0x7c00003ffffc00003ff,
  0xf800000000003ffffc0000000ffc00,
  0x1f0001f0000000000fffe0000000001f07c00,
  0x3e00000000000003ff07c1f000000001ff8000,
  0xf8000003e000000f801ff8000000000001f0001f,
  0x1f0000007c0000000003e000000000000001f003e0,
  0x3e00001f000000001f07c000000000000003e000000,
  0x7c00003e00000007fe0000000000000000003e000000,
  0xf8000f800000000f83ff000000000000000f83e000000,
  0x1f0000000000ffc0000000000000000007fe000000,
  0x1f000000000007fff07c1f000000000000000ffc1f00000,
  0x3e0000000001ff83e0f8000003e0000000001f07c0007c00,
  0x7c0000000003e0003e00000000000000000001ff800000000,
  0xf800000000003e007c00f800000000f8000003e0f8000f8000,
  0x7c1f0000000000000000000007c000000000000,
  0xf8000f80000000000000000000001f0000000000,
  0x3e0003e0ffc000000007c000000007c1f07c000000000000,
  0x7c0007c00f80000000000000000000001ff80000000000000,
  0xf800007c1f00000000000001f0000007fe0f80000000000000,
  0x1f00000fffe0000000000000000003e0f83ff00000003e000000,
  0x3e0000000001f07c0000000000000000007c000000007c0000000,
  0x7c000001f07c000000000000000000001fffc000001f0000000000,
  0xf80000001f003e0000000000000000003e007c00003e00000000000,
  0x3e0f8000003e00000000000f8000f8000000000000000000,
  0x1f003e0003ff0000000000000000000007c00f800007c0007c0000000,
  0x3e000000ffc1ff800000000f800000000003ff00000f8000f800000000,
  0x3e00001f000000001f0001f07c0000000000000000000000,
  0x7c0007c1f07fe0000000000000000003fff80000001f0001f0000000000,
  0xf8000f801ff80000000007c000001f07c0000000003e0003e00000000000,
  0x1f0001f00000000000000007c00f801f000000000007c000000000000,
  0x3e00001f000000000000000003e0fffe00000000000f80000000000000,
  0x7c00000000000000000003e0f8000f8000000000001f000000000000000,
  0x1f00000fffe00000000000003ff07fe0000000000007c00000000000000000,
  0x1f07c00f800000000ffc1ff80000001f00000f8000000000000000000,
  0x3e007c000000000000f83e000000003e00001f00000000000000000000,
  0x3e0f8000003e00001f003e00000007c00003e000000000000000000000,
  0x1ffffff000000000007ffff800000000f80000000000000000000000000000,
  0xf8000000000001f000000001f0001f000000000000000000000000000000,
  0x1f000000000007fff00000f8000003e0000000000000000000000000000000,
  0x1f0000000000f801f0001f0000007c00000000000000000000000000000000,
  0x1f000000001f003e0003e00001f00000000000000000000000000000000000,
  0x1f000000001fffc0007c00003e000000000000000000000000000000000000,
  0x1f00000f8000f800000000000000000000000000000000000000,
  0x3ff000000001f0000000000000000000000000000000000000000,
  0x3ffffc1f0001f000000000000000000000000000000000000000000000]
def adj (i : Nat) := rows49[i]?.getD 0
private def rimMask : Nat := 0x111b0000f30
private def spread : Nat := 0x1084210842108421084210842108421084210842108421084210842108421

private theorem graph_ok : ∀ i j : Site, ∀ k : Ink,
    (adj i.val).testBit (5*j.val+k.val) = true → Edge i j := by decide +kernel
private theorem rim_ok : ∀ i : Site, rimMask.testBit i.val = true → Rim i := by decide +kernel
private theorem spread_ok : ∀ j : Site, ∀ k : Ink, ∀ m : Fin 32,
    (spread * m.val).testBit (5*j.val+k.val) = m.val.testBit k.val := by decide +kernel

private def masks (r : Bool) : List Nat :=
  if r then [3,5,6,9,10,12,17,18,20,24] else [1,2,4,8,16]
private def options (r : Bool) (b : Nat) := (masks r).filter fun m => m &&& b == 0
private def Selected (d : Finset Ink) (m : Nat) := ∀ k : Ink, m.testBit k.val = true → k ∈ d
private instance (d m) : Decidable (Selected d m) := inferInstanceAs (Decidable (∀ _, _))

-- This is the only enumeration of color subsets in the soundness argument.
private theorem pick : ∀ (r : Bool) (d : Finset Ink) (b : Fin 32),
    (if r then 2 else 1) ≤ d.card → (∀ k ∈ d, b.val.testBit k.val = false) →
    ∃ m ∈ options r b.val, m < 32 ∧ Selected d m := by decide +kernel

private def Fits (D : Site → Finset Ink) (s : Nat) :=
  ∀ j : Site, ∀ k ∈ D j, s.testBit (5*j.val+k.val) = false
def put (s i m : Nat) := s ||| (adj i &&& (spread * m))
def choices (s i : Nat) := options (rimMask.testBit i) ((s >>> (5*i)) % 32)
def Dead (s : Nat) := ∀ D, Assignment D → Fits D s → False

private theorem fits_put {D : Site → Finset Ink} (h : Assignment D) {s : Nat}
    (hs : Fits D s) (i : Site) {m : Nat} (hm : m < 32) (hc : Selected (D i) m) :
    Fits D (put s i.val m) := by
  intro j k hk
  simp only [put, Nat.testBit_or, Nat.testBit_and, hs j k hk, Bool.false_or,
    spread_ok j k ⟨m, hm⟩]
  cases e : (adj i.val).testBit (5*j.val+k.val) <;> simp only [Bool.false_and, Bool.true_and]
  cases em : m.testBit k.val
  · rfl
  · exact False.elim (Finset.disjoint_left.mp (h.disjoint i j (graph_ok i j k e)) (hc k em) hk)

private theorem has_child {D : Site → Finset Ink} (h : Assignment D) {s : Nat}
    (hs : Fits D s) (i : Site) : ∃ m ∈ choices s i.val, Fits D (put s i.val m) := by
  let b : Fin 32 := Fin.ofNat 32 (s >>> (5*i.val))
  have hb (k : Ink) (hk : k ∈ D i) : b.val.testBit k.val = false := by
    change (((s >>> (5*i.val)) % (2^5)).testBit k.val) = false
    rw [Nat.testBit_mod_two_pow _ 5, Nat.testBit_shiftRight, hs i k hk, Bool.and_false]
  have hd : (if rimMask.testBit i.val then 2 else 1) ≤ (D i).card := by
    split <;> rename_i e
    · exact h.two i (rim_ok i e)
    · exact Finset.card_pos.mpr (h.nonempty i)
  obtain ⟨m,hm,hl,hc⟩ := pick _ (D i) b hd hb
  exact ⟨m,hm,fits_put h hs i hl hc⟩

/-- Search hints contain only a site per node. The kernel checks the list of
children against *all* non-conflicting masks at that site. -/
inductive Tree where
  | node (i : Nat) (children : List Tree)

private def matchAll {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], _ => true
  | _::_, [] => false
  | a::as, b::bs => p a b && matchAll p as bs

private theorem of_matchAll {α β : Type} {p : α → β → Bool} {as : List α} {bs : List β}
    (h : matchAll p as bs = true) {m : α} (hm : m ∈ as) : ∃ b, p m b = true := by
  induction as generalizing bs with
  | nil => cases hm
  | cons a as ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hm with rfl | h'
      · exact ⟨b,h₁⟩
      · exact ih h₂ h'

def check : Nat → Nat → Tree → Bool
  | 0, _, _ => false
  | n+1, s, .node i ts => decide (i < 49) &&
      matchAll (fun m t => check n (put s i m) t) (choices s i) ts

theorem sound : ∀ n s t, check n s t = true → Dead s
  | 0, _, _, ht => by cases ht
  | n+1, s, .node i ts, ht => by
    obtain ⟨hi,h⟩ := Bool.and_eq_true_iff.mp ht
    intro D hD hs
    obtain ⟨m,hm,hfit⟩ := has_child hD hs ⟨i,of_decide_eq_true hi⟩
    obtain ⟨t,hc⟩ := of_matchAll h hm
    exact sound n _ t hc D hD hfit

def start := put (put 0 4 3) 8 12

-- Relabel two disjoint pairs, without assuming any upper bound on |D i|.
private theorem fifth : ∀ a b c d : Ink, a ≠ b → c ≠ d → a ≠ c → a ≠ d → b ≠ c → b ≠ d →
    ∃ z : Ink, Function.Bijective (![a,b,c,d,z] : Ink → Ink) := by decide +kernel

theorem no_assignment_of_dead (hn : Dead start) (D : Site → Finset Ink) : ¬ Assignment D := by
  intro h
  obtain ⟨a,b,ha,hb,hab⟩ := Finset.one_lt_card_iff.mp (h.two 4 (by decide +kernel))
  obtain ⟨c,d,hc,hd,hcd⟩ := Finset.one_lt_card_iff.mp (h.two 8 (by decide +kernel))
  have cross {x y : Ink} (hx : x ∈ D 4) (hy : y ∈ D 8) : x ≠ y := by
    rintro rfl
    exact Finset.disjoint_left.mp (h.disjoint 4 8 (by decide +kernel)) hx hy
  obtain ⟨z,hz⟩ := fifth a b c d hab hcd (cross ha hc) (cross ha hd) (cross hb hc) (cross hb hd)
  let p := Equiv.ofBijective _ hz
  let E (i : Site) := (D i).map p.symm.toEmbedding
  have mem (i : Site) (k : Ink) : k ∈ E i ↔ p k ∈ D i := Finset.mem_map_equiv
  have hE : Assignment E := {
    nonempty := fun i => (h.nonempty i).map
    two := fun i hr => (Finset.card_map _).symm ▸ h.two i hr
    disjoint := fun i j he => Finset.disjoint_left.mpr fun {k} hi hj =>
      Finset.disjoint_left.mp (h.disjoint i j he) ((mem i k).mp hi) ((mem j k).mp hj) }
  have h4 : Selected (E 4) 3 := by
    intro k hk; apply (mem 4 k).mpr
    fin_cases k <;> first | exact ha | exact hb | cases hk
  have h8 : Selected (E 8) 12 := by
    intro k hk; apply (mem 8 k).mpr
    fin_cases k <;> first | exact hc | exact hd | cases hk
  have h0 : Fits E 0 := by simp [Fits]
  exact hn E hE (fits_put hE (fits_put hE h0 4 (by decide) h4) 8 (by decide) h8)

end HNLocal.Stencil.Compact49
