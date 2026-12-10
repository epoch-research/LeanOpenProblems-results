import Submission.LightRoutePieces
import Submission.LightRoutePacking
import Submission.Reservoir

noncomputable section
open scoped Classical
namespace Erdos571
open Paths
namespace LightRoute
open Finset Function

variable {V : Type} {k : ℕ}

private theorem poles {n : ℕ} {a b : V} {p : Fin n → V} (hn : (full a b p).Nodup) :
    a ≠ b ∧ ∀ j, p j ≠ a ∧ p j ≠ b := by
  obtain ⟨ha, hn⟩ := List.nodup_cons.mp hn
  refine ⟨fun he => ha (List.mem_append_right _ (by simp [he])), ?_⟩
  intro j
  have hj : p j ∈ List.ofFn p := List.mem_ofFn.mpr ⟨j,rfl⟩
  exact ⟨fun he => ha (List.mem_append_left _ (he ▸ hj)), (List.nodup_append.mp hn).2.2 _ hj _ (by simp)⟩

private theorem chainParts {G : SimpleGraph V} {a b : V} {p : Fin (k+2) → V}
    (hc : (full a b p).IsChain G.Adj) : G.Adj a (link p).1 ∧ G.Adj b (link p).2 ∧
      ((link p).1 :: (List.ofFn (inner p) ++ [(link p).2])).IsChain G.Adj := by
  rw [full, middle_eq, List.cons_append, List.append_assoc] at hc
  obtain ⟨hax, hm⟩ := List.isChain_cons_cons.mp hc
  obtain ⟨hm, hyb, _⟩ := List.isChain_cons_append_cons_cons.mp hm
  exact ⟨hax, hyb.symm, hm⟩

/-- Index the packed paths by their distinct links. The colors distinguish
positions, while the packing distinguishes paths *at* every private position. -/
private theorem assemble [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V}
    {c : V → Fin (k+2)} {T : Finset (Fin (k+2) → V)} (hne : T.Nonempty)
    (paths : ∀ p ∈ T, (full a b p).Nodup ∧ (full a b p).IsChain G.Adj)
    (layered : ∀ p ∈ T, ∀ j, c (p j) = j)
    (he : Set.InjOn (link (V := V) (k := k)) T) (hm : ∀ i : Fin k, Set.InjOn (fun p : Fin (k+2) → V => inner p i) T) :
    ∃ R : Router G k, R.X.card ≤ G.degree a ∧ R.Y.card ≤ G.degree b ∧ R.links.card = T.card := by
  let side (w : V) (j : Fin (k+2)) := (G.neighborFinset w).filter fun v => c v = j ∧ v ≠ a ∧ v ≠ b
  have color {w j v} (h : v ∈ side w j) : c v = j := (mem_filter.mp h).2.1
  let E := T.image link
  choose pick hpick hlink using fun e : {u // u ∈ E} => mem_image.mp e.property
  obtain ⟨p₀, hp₀⟩ := hne
  let R : Router G k := {
    a := a, b := b, X := side a 0, Y := side b (Fin.last (k+1)), links := E
    mid := fun e => inner (pick e)
    hAB := (poles (paths p₀ hp₀).1).1
    sep := disjoint_left.mpr fun _ hx hy => Fin.last_pos.ne ((color hx).symm.trans (color hy))
    outA := by simp [side]
    outB := by simp [side]
    onX := fun x hx => (G.mem_neighborFinset a x).mp (mem_filter.mp hx).1
    onY := fun y hy => (G.mem_neighborFinset b y).mp (mem_filter.mp hy).1
    ends := by
      intro e he
      obtain ⟨p,hp,rfl⟩ := mem_image.mp he
      have h := chainParts (paths p hp).2
      have out := (poles (paths p hp).1).2
      exact ⟨mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr h.1, layered p hp _, out _⟩,
        mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr h.2.1, layered p hp _, out _⟩⟩
    privateMid := by
      rintro ⟨e,i⟩ ⟨f,j⟩ hij
      have hpos : slot i = slot j := (layered _ (hpick e) _).symm.trans
        ((congrArg c hij).trans (layered _ (hpick f) _))
      obtain rfl : i = j := by simpa only [slot, Fin.succ_inj, Fin.castSucc_inj] using hpos
      have hpath := hm i (hpick e) (hpick f) hij
      exact Prod.ext (Subtype.ext ((hlink e).symm.trans ((congrArg link hpath).trans (hlink f)))) rfl
    outMid := by
      intro e i
      have hout := (poles (paths _ (hpick e)).1).2 (slot i)
      refine ⟨hout.1, hout.2, ?_⟩
      intro h
      have hcol := layered _ (hpick e) (slot i)
      rcases mem_union.mp h with hx | hy
      · exact Fin.succ_ne_zero _ (hcol.symm.trans (color hx))
      · exact Fin.ne_of_lt (show slot i < Fin.last (k+1) from Nat.succ_lt_succ i.isLt)
          (hcol.symm.trans (color hy))
    chain := by
      intro e
      rw [← hlink e]
      exact (chainParts (paths _ (hpick e)).2).2.2 }
  exact ⟨R, card_le_card (filter_subset ..), card_le_card (filter_subset ..), card_image_of_injOn he⟩

end LightRoute

open LightRoute in
/-- Many long paths with light short pieces produce a dense router on two neighborhoods. -/
theorem light_router (k K L : ℕ) (hK : 0 < K) (hL : 0 < L) :
    ∃ C : ℕ, 0 < C ∧ ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (d : ℕ) (hd : 0 < d) (hG : BetweenDegrees G d (K*d)) (S : ℕ → Finset (List V)),
      bounded S L (k+2) →
      let Good := (paths G (k+3)).filter (fun p => ∀ i, 1 ≤ i → i ≤ k+1 → ∀ z, z+i ≤ k+3 → (p.drop z).take (i+1) ∈ S i)
      Fintype.card V * d^(k+3) ≤ 2^(k+4) * Good.card →
        ∃ R : Router G k, R.X.card + R.Y.card ≤ 2*K*d ∧ d^(k+3) ≤ C * Fintype.card V * R.links.card := by
  let C := 2^(k+4) * (k+2)^(k+2) * (L + k*L^2)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro V _ _ G _ d hd hG S hb
  change Fintype.card V * d^(k+3) ≤ 2^(k+4) * (good G S k).card → _
  intro hmany
  obtain ⟨a,b,c,P,hP,hselect⟩ := select G S k
  have hgood := fun p hp => (hP p hp).1
  obtain ⟨T,hTP,he,hm,hpack⟩ := pack P link inner
    (fun t _ => card_link hb hgood (link t))
    (fun t _ i => card_slot hb hgood i (inner t i))
  have hsize : d^(k+3) ≤ C * Fintype.card V * T.card := by
    apply Nat.le_of_mul_le_mul_left (hc := Fintype.card_pos (α := V))
    calc
      _ ≤ _ := hmany
      _ ≤ _ := Nat.mul_le_mul_left _ hselect
      _ ≤ 2^(k+4) * ((Fintype.card V)^2 * (k+2)^(k+2) * ((L + k*L^2) * T.card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpack)
      _ = _ := by dsimp only [C]; rw [pow_two]; ac_rfl
  have hne : T.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero (by
    intro h
    rw [h, mul_zero] at hsize
    exact (pow_pos hd _).not_ge hsize))
  obtain ⟨R,hX,hY,hlinks⟩ := assemble hne
    (fun p hp => (mem_paths.mp (Finset.mem_filter.mp (hgood p (hTP hp))).1).2)
    (fun p hp => (hP p (hTP hp)).2) he hm
  refine ⟨R, ?_, hlinks ▸ hsize⟩
  calc
    R.X.card + R.Y.card ≤ K*d + K*d := Nat.add_le_add (hX.trans (hG a).2) (hY.trans (hG b).2)
    _ = _ := by ring

end Erdos571
