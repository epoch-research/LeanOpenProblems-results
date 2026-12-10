import Submission.Upper.FourDouble

/-! Charges for unusable rays and for endpoint multiplicity in a surviving
double. The latter uses the filter only at the *ordered first* ray. -/

namespace Erdos571.Local.Four
open Finset SimpleGraph Batch Bounce Pool

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Rich incidences are indexed by `(sink,source)`. The large lists at the
centers may overlap. Each ray is an ordinary neighbor of its sink and is
four-rich to the lists at *both* centers off the diagonal. -/
structure Rays (G : SimpleGraph V) [DecidableRel G.Adj] (D g Q : ℕ) where
  centers : Finset V
  size : centers.card ≤ D
  marks : V → Finset V
  mark_adj : ∀ w, marks w ⊆ G.neighborFinset w
  wide : ∀ w ∈ centers, g ≤ (marks w).card
  rays : V → V → Finset V
  ray_adj : ∀ w u, rays w u ⊆ G.neighborFinset w
  both : ∀ w u, ∀ b ∈ rays w u, ∀ v, (v ∈ marks w ∨ v ∈ marks u) → v ≠ b → RichEnds G 4 Q v b

def squareMass (W : Finset V) (B : V → V → Finset V) := ∑ w ∈ W, ∑ u ∈ W, (B w u).card^2

/-- At a thin ray and fixed centers, at most `M` possible leaves, then at
most `L²` second witnesses per leaf. No crossing bound is needed here. -/
lemma thin_cost {D L M : ℕ} {cut : ℕ → ℕ} (bd : Counts cut 2 L) (deg : ∀ v, G.degree v ≤ D)
    (F : Finset (Double G)) {x : V} (tw : ∀ e ∈ F, Twin cut x e) (W : Finset V) (size : W.card ≤ D)
    (atW : ∀ e ∈ F, center e.1 ∈ W ∧ center e.2 ∈ W) (Y : V → V → V → Finset V)
    (thin : ∀ e ∈ F, leaf e.1 ∈ Y (center e.1) (ray e.1) (center e.2) ∧ (Y (center e.1) (ray e.1) (center e.2)).card ≤ M) :
    F.card ≤ ((L*L)*M)*D^3 := by
  classical
  let K := W.sigma fun w ↦ (G.neighborFinset w).sigma fun _ ↦ W
  let key (e : Double G) : Σ _ : V, Σ _ : V, V := ⟨center e.1,ray e.1,center e.2⟩
  have maps (e : Double G) (he : e ∈ F) : key e ∈ K := mem_sigma.mpr ⟨(atW e he).1,mem_sigma.mpr
    ⟨(G.mem_neighborFinset ..).mpr (ray_adj e.1).symm,(atW e he).2⟩⟩
  have nK : K.card ≤ D^3 := by
    rw [card_sigma]; apply le_trans (sum_le_sum (g := fun _ ↦ D*D) (fun w _ ↦ ?_))
    · simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using (Nat.mul_le_mul_right (D*D) size).trans_eq (by ring)
    · simpa [card_sigma] using Nat.mul_le_mul (deg w) size
  apply le_trans (card_le_mul_card_image_of_maps_to maps ((L*L)*M) ?_) (Nat.mul_le_mul_left _ nK)
  intro k _; let H := binAt F key k
  rw [← bin_eq]; change H.card ≤ _
  rcases H.eq_empty_or_nonempty with eq | ⟨z,hz⟩
  · simp [eq]
  have read {e : Double G} (he : e ∈ H) : e ∈ F ∧ center e.1 = k.1 ∧ ray e.1 = k.2.1 ∧ center e.2 = k.2.2 :=
    ⟨(mem_bin.mp he).1,congrArg Sigma.fst (mem_bin.mp he).2,congrArg (fun k ↦ k.2.1) (mem_bin.mp he).2,
      congrArg (fun k ↦ k.2.2) (mem_bin.mp he).2⟩
  have hy {e : Double G} (he : e ∈ H) := thin e (read he).1
  have hit (e : Double G) (he : e ∈ H) : leaf e.1 ∈ Y k.1 k.2.1 k.2.2 := by
    simpa only [(read he).2.1,(read he).2.2.1,(read he).2.2.2] using (hy he).1
  have sm : (Y k.1 k.2.1 k.2.2).card ≤ M := by
    simpa only [(read hz).2.1,(read hz).2.2.1,(read hz).2.2.2] using (hy hz).2
  apply le_trans (card_le_mul_card_image_of_maps_to hit (L*L) ?_) (Nat.mul_le_mul_left _ sm)
  intro y _; let T := H.filter fun e ↦ leaf e.1 = y
  have mh {e : Double G} (he : e ∈ T) := read (mem_filter.mp he).1
  have eqp (e : Double G) (he : e ∈ T) (f : Double G) (hf : f ∈ T) : e.1 = f.1 :=
    path_ext ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) ((mh he).2.2.1.trans (mh hf).2.2.1.symm)
      ((mh he).2.1.trans (mh hf).2.1.symm) ((tw e (mh he).1).first.trans (tw f (mh hf).1).first.symm)
  change T.card ≤ L*L
  rw [← card_image_of_injOn (f := Prod.snd) (fun e he f hf eq ↦ Prod.ext (eqp e he f hf) eq)]
  have info (p : Path G) (hp : p ∈ T.image Prod.snd) : leaf p = y ∧ pivot p = x ∧ center p = k.2.2 ∧ LightTo cut 2 p := by
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    have ht := tw e (mh he).1
    exact ⟨ht.shared.symm.trans (mem_filter.mp he).2,ht.second,(mh he).2.2.2,ht.light₂⟩
  exact middle_bound bd _ (j := 2) (by decide) (by decide) (fun p hp ↦ (info p hp).1) (fun p hp ↦ (info p hp).2.1)
    (fun p hp ↦ (info p hp).2.2.1) (fun p hp ↦ (info p hp).2.2.2)

omit [Fintype V] [DecidableRel G.Adj] in
/-- After discarding thin rays at either end, the overlap filter bounds
multiplicity by `B` at each fixed ordered quadruple of inner names. -/
lemma cross_cost {B : ℕ} {cut : ℕ → ℕ} (F : Finset (Double G)) {x : V} (tw : ∀ e ∈ F, Twin cut x e)
    (W : Finset V) (R : V → V → Finset V) (U E : V → Finset V)
    (cross : ∀ b c, c ∉ E b → (nbr (U b) G.Adj c).card ≤ B)
    (used : ∀ e ∈ F, center e.1 ∈ W ∧ center e.2 ∈ W ∧
      ray e.1 ∈ R (center e.1) (center e.2) ∧ ray e.2 ∈ R (center e.2) (center e.1) ∧
      leaf e.1 ∈ U (ray e.1) ∧ ray e.2 ∉ E (ray e.1)) : F.card ≤ B*(2*squareMass W R) := by
  classical
  let key (e : Double G) := (center e.1,center e.2)
  have fee (k : V × V) (_ : k ∈ W ×ˢ W) : (binAt F key k).card ≤ B*((R k.1 k.2).card*(R k.2 k.1).card) := by
    let H := binAt F key k
    have mk {e : Double G} (he : e ∈ H) : center e.1 = k.1 ∧ center e.2 = k.2 :=
      ⟨congrArg Prod.fst (mem_bin.mp he).2,congrArg Prod.snd (mem_bin.mp he).2⟩
    let raykey (e : Double G) := (ray e.1,ray e.2)
    have maps (e : Double G) (he : e ∈ H) : raykey e ∈ R k.1 k.2 ×ˢ R k.2 k.1 := by
      have h := used e (mem_bin.mp he).1
      rw [← (mk he).1,← (mk he).2]; exact mem_product.mpr ⟨h.2.2.1,h.2.2.2.1⟩
    rw [← card_product]
    apply card_le_mul_card_image_of_maps_to maps
    intro bc _; let Z := H.filter fun e ↦ raykey e = bc
    have info {e : Double G} (he : e ∈ Z) : e ∈ F ∧ Twin cut x e ∧ ray e.1 = bc.1 ∧ ray e.2 = bc.2 :=
      ⟨(mem_bin.mp (mem_filter.mp he).1).1,tw _ (mem_bin.mp (mem_filter.mp he).1).1,
        congrArg Prod.fst (mem_filter.mp he).2,congrArg Prod.snd (mem_filter.mp he).2⟩
    change Z.card ≤ B; rcases Z.eq_empty_or_nonempty with eq | ⟨z,hz⟩
    · simp [eq]
    have away := (used z (info hz).1).2.2.2.2.2
    rw [(info hz).2.2.1,(info hz).2.2.2] at away
    apply le_trans _ (cross bc.1 bc.2 away)
    apply card_le_card_of_injOn (fun e ↦ leaf e.1)
    · intro e he; obtain ⟨hf,hh,hb,hc⟩ := info he
      refine mem_nbr.mpr ⟨hb ▸ (used e hf).2.2.2.2.1,?_⟩
      change G.Adj bc.2 (leaf e.1)
      rw [← hc,hh.shared]; exact (leaf_adj e.2).symm
    · intro e he f hf eq; obtain ⟨_,h₁,b₁,c₁⟩ := info he; obtain ⟨_,h₂,b₂,c₂⟩ := info hf
      have p := mk (mem_filter.mp he).1; have q := mk (mem_filter.mp hf).1
      exact Prod.ext (path_ext eq (b₁.trans b₂.symm) (p.1.trans q.1.symm) (h₁.first.trans h₂.first.symm))
        (path_ext (h₁.shared.symm.trans (eq.trans h₂.shared)) (c₁.trans c₂.symm) (p.2.trans q.2.symm) (h₁.second.trans h₂.second.symm))
  have cnt := card_le_fibers F (W ×ˢ W) key (fun e he ↦ mem_product.mpr ⟨(used e he).1,(used e he).2.1⟩) _ fee
  rw [← mul_sum,sum_product] at cnt
  apply cnt.trans; apply Nat.mul_le_mul_left
  let f (w u : V) := (R w u).card
  have per (w u : V) : f w u*f u w ≤ f w u^2+f u w^2 := by
    simp only [pow_two]
    rcases le_total (f w u) (f u w) with h | h
    · exact (Nat.mul_le_mul_right _ h).trans (Nat.le_add_left ..)
    · exact (Nat.mul_le_mul_left _ h).trans (Nat.le_add_right ..)
  have le := sum_le_sum (s := W) fun w _ ↦ sum_le_sum (s := W) fun u _ ↦ per w u
  simp only [sum_add_distrib] at le
  rw [sum_comm (f := fun w u ↦ f u w^2)] at le
  exact le.trans_eq (by dsimp [squareMass,f]; omega)

end Erdos571.Local.Four
