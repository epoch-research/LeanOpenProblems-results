import Submission.Stages
import Submission.ThinBasic

/-! The parking pass on the payload (the original edges minus **all** reserves).
At each step freeze its active internal edges, then thin only the complement. -/
namespace EG184.Parking

open Finset Thin

lemma mem_inside_pair {E : ES} {D : Block} {x y : ℕ} :
    s(x,y) ∈ inside E D ↔ s(x,y) ∈ E ∧ x ∈ D ∧ y ∈ D := by
  classical
  change (s(x,y) ∈ E.filter (fun e => ∀ v ∈ e, v ∈ D)) ↔ _
  rw [mem_filter]
  refine and_congr_right fun _ => ⟨fun h => ⟨h _ (Sym2.mem_mk_left ..), h _ (Sym2.mem_mk_right ..)⟩, ?_⟩
  rintro ⟨hx, hy⟩ z hz
  rcases Sym2.mem_iff.mp hz with rfl | rfl <;> assumption

lemma mem_Z {l : ℕ} {m : Marks l} {i : Fin l} {x : ℕ} :
    x ∈ m.Z i ↔ ∃ j ≤ i, x ∈ m.U j := by simp [Marks.Z]

/-- Keep a disjoint block intact while stripping the payload. -/
lemma strip_frame {D F R : ES} {k : ℕ} (h : Strip F R k) (hd : Disjoint D F) :
    Strip (D ∪ F) (D ∪ R) k := by
  refine ⟨union_subset_union_right h.1, ?_⟩
  have eq : (D ∪ F) \ (D ∪ R) = F \ R := by
    ext e; simp only [mem_sdiff, mem_union]
    have : e ∈ D → e ∉ F := fun hD hF => disjoint_left.mp hd hD hF
    tauto
  rw [eq]; exact h.2

private lemma rich_up {F E : ES} {M : ℕ} {B : Block} (hFE : F ⊆ E) (h : Rich F M B) :
    Rich E M B := by
  have hn (u : ℕ) : nb F u ⊆ nb E u := fun _ hy => mem_nb.mpr (hFE (mem_nb.mp hy))
  exact fun x hx y hy hxy => (h x hx y hy hxy).trans (card_le_card (inter_subset_inter (hn x) (hn y)))

/-- The sparse estimate must hold with the *subgraph's own order*. Richness is
transported in the opposite direction, back to the graph in `MarkOK.maximal`. -/
private theorem round {l b : ℕ} {s : Scales l b} {m : Marks l} {E : ES} {A : Block}
    (sparse : RichSparse) (cheap : CheapCycles) (hb : 64 ≤ b) (hs : Simple E)
    (hA : verts E ⊆ A) (hm : MarkOK s m E A) (i : Fin l) (X : ES) (hX : X ⊆ E) :
    ∃ R k, Strip (X \ inside X (m.Z i)) R k ∧ k*s.p i ≤ A.card ∧ R.card ≤ A.card*(s.p i)^1000 := by
  classical
  let N := X \ inside X (m.Z i)
  have hN : N ⊆ E := sdiff_subset.trans hX
  have hp := hb.trans (s.low i)
  apply cheap N A (s.p i) (hs.mono hN) ((verts_mono hN).trans hA) hp
  intro F hF
  have hFE := hF.trans hN
  have hFA := (verts_mono hFE).trans hA
  let I := verts F \ m.Z i
  apply sparse F I (verts F) ((s.p i)^16) ((s.p i)^100) (hs.mono hFE) Subset.rfl
  · intro e he
    obtain ⟨hex, hnot⟩ := mem_sdiff.mp (hF he)
    have hsome : ¬ ∀ v ∈ e, v ∈ m.Z i := fun hall => hnot (mem_filter.mpr ⟨hex, hall⟩)
    push Not at hsome
    obtain ⟨v, hv, hz⟩ := hsome
    exact ⟨v, mem_sdiff.mpr ⟨mem_verts.mpr ⟨e, he, hv⟩, hz⟩, hv⟩
  · intro B hB hr
    exact hm.maximal i B (hB.trans (sdiff_subset_sdiff_left _ hFA)) (rich_up hFE hr)
  · exact Nat.pow_pos (by omega) (n := 100)
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by decide)

/-- Prechoose each local residual on a subtype of the original edge set, then
iterate those choices. The natural-number sequence is held fixed after step `l`. -/
private theorem sequence {l b : ℕ} {s : Scales l b} {m : Marks l} {E : ES} {A : Block}
    (sparse : RichSparse) (cheap : CheapCycles) (hb : 64 ≤ b) (hs : Simple E)
    (hA : verts E ⊆ A) (hm : MarkOK s m E A) :
    ∃ (X : ℕ → ES) (w : Fin l → ℕ), X 0 = E \ m.allRes ∧ (∀ r, X r ⊆ E) ∧ Antitone X ∧
      ∀ i : Fin l, Strip (X i.val \ inside (X i.val) (m.Z i)) (X (i.val+1)) (w i) ∧
        w i*s.p i ≤ A.card ∧ (X (i.val+1)).card ≤ A.card*(s.p i)^1000 := by
  classical
  let D := {F : ES // F ⊆ E}
  choose R k hstrip hcost hsize using fun (i : Fin l) (F : D) =>
    round sparse cheap hb hs hA hm i F.1 F.2
  let advance (r : ℕ) (F : D) : D := if hr : r < l then
    ⟨R ⟨r,hr⟩ F, ((hstrip ⟨r,hr⟩ F).1.trans sdiff_subset).trans F.2⟩ else F
  let run : ℕ → D := Nat.rec ⟨E \ m.allRes, sdiff_subset⟩ advance
  let X (r : ℕ) : ES := (run r).1
  have eq (i : Fin l) : X (i.val+1) = R i (run i.val) := by
    change (advance i.val (run i.val)).1 = _
    simp only [advance, dif_pos i.isLt]
  refine ⟨X, fun i => k i (run i.val), rfl, fun r => (run r).2, ?_, ?_⟩
  · apply antitone_nat_of_succ_le
    intro r
    by_cases hr : r < l
    · have hi := eq ⟨r,hr⟩
      change X (r+1) ⊆ X r
      rw [hi]; exact (hstrip ⟨r,hr⟩ (run r)).1.trans sdiff_subset
    · change (advance r (run r)).1 ⊆ (run r).1
      simp only [advance, dif_neg hr, Subset.rfl]
  · intro i
    rw [eq]; exact ⟨hstrip i _, hcost i _, hsize i _⟩

/-- Telescope the local strips, leaving all previously parked edges untouched;
the terminal active graph is charged at its full cardinality. -/
private theorem collect {l : ℕ} (X : ℕ → ES) (H : Fin l → ES) (w : Fin l → ℕ)
    (hsub : ∀ i, H i ⊆ X i.val)
    (hstep : ∀ i : Fin l, Strip (X i.val \ H i) (X (i.val+1)) (w i)) :
    Strip (X 0) (univ.biUnion H) ((∑ i, w i) + (X l).card) := by
  classical
  induction l generalizing X with
  | zero => simpa [Strip] using (Pay.singles (X 0))
  | succ l ih =>
    have tail := ih (fun r => X (r+1)) (fun j => H j.succ) (fun j => w j.succ)
      (fun j => hsub j.succ) (fun j => hstep j.succ)
    have h0 := hstep 0
    have head := strip_frame h0 sdiff_disjoint.symm
    rw [union_sdiff_of_subset (hsub 0)] at head
    have together := head.trans (strip_frame tail (sdiff_disjoint.symm.mono_right h0.1))
    have hu : univ.biUnion H = H 0 ∪ univ.biUnion (fun j : Fin l => H j.succ) := by
      ext e; simp [Fin.exists_fin_succ]
    rw [hu, Fin.sum_univ_succ, Nat.add_assoc]; exact together

lemma next_power {l b : ℕ} (s : Scales l b) {i j : Fin l} (h : i.val+1 = j.val) :
    (s.p i)^1000 = (s.p j)^1000000 := by rw [s.next i j h, ← pow_mul]

/-- Unthinned parked edges, still indexed by their time of arrival. -/
structure RawOK {l b : ℕ} (s : Scales l b) (m : Marks l) (E : ES) (A : Block)
    (H : Fin l → ES) : Prop where
  strip : Strip (E \ m.allRes) (univ.biUnion H) ((2+b^1000)*A.card)
  dis : Set.univ.PairwiseDisjoint H
  size : ∀ i, (H i).card ≤ A.card*(s.p i)^1000000
  ends : ∀ i e, e ∈ H i → ∃ u ∈ m.U i, ∃ v ∈ m.Z i, e = s(u,v)

/-- Park all internal active edges before each cheap thinning. -/
theorem raw_of_inputs (sep : ScaleSep) (sparse : RichSparse) (cheap : CheapCycles)
    {l b : ℕ} (s : Scales l b) (m : Marks l) (E : ES) (A : Block) (hb : 64 ≤ b) (hl : 0 < l)
    (hinit : ∀ i : Fin l, i.val = 0 → E.card ≤ A.card*(s.p i)^1000000)
    (hs : Simple E) (hA : verts E ⊆ A) (hm : MarkOK s m E A) : ∃ H, RawOK s m E A H := by
  classical
  obtain ⟨X, w, h0, hXE, hanti, hstep⟩ := sequence sparse cheap hb hs hA hm
  let H (i : Fin l) := inside (X i.val) (m.Z i)
  have hsub (i : Fin l) : H i ⊆ X i.val := inside_sub ..
  have hres (i : Fin l) : X (i.val+1) ⊆ X i.val \ H i := (hstep i).1.1
  have apart {i j : Fin l} (hij : i < j) : Disjoint (H i) (H j) := by
    apply disjoint_left.mpr
    intro e hi hj
    exact (mem_sdiff.mp (hres i (hanti (show i.val+1 ≤ j.val from hij) (hsub j hj)))).2 hi
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · have hsum : ∑ i, w i ≤ 2*A.card := by
      simpa using Kernel.sum_inverse univ s.p w A.card 1 (fun i j hij =>
        (Nat.mul_le_mul_left 2 (Nat.le_self_pow (by decide : 20 ≠ 0) (s.p j))).trans (sep s hb i j hij))
        (fun i _ => (hstep i).2.1) (fun i _ => (by omega : 1 ≤ b).trans (s.low i))
    let last : Fin l := ⟨l-1, by omega⟩
    have heq : last.val+1 = l := by dsimp [last]; omega
    have hlast := (hstep last).2.2
    rw [heq, s.last last heq] at hlast
    have hall := collect X H w hsub (fun i => (hstep i).1)
    rw [h0] at hall
    apply strip_le hall
    calc
      _ ≤ 2*A.card + A.card*b^1000 := Nat.add_le_add hsum hlast
      _ = _ := by rw [Nat.add_mul, Nat.mul_comm (b^1000)]
  · intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    exacts [apart h, (apart h).symm]
  · intro i
    have hcard := card_le_card (hsub i)
    by_cases hi : i.val = 0
    · exact hcard.trans ((card_le_card (hXE _)).trans (hinit i hi))
    · let j : Fin l := ⟨i.val-1, (Nat.sub_le ..).trans_lt i.isLt⟩
      have hji : j.val+1 = i.val := by dsimp [j]; omega
      have hh := (hstep j).2.2
      rw [hji, next_power s hji] at hh
      exact hcard.trans hh
  · intro i e
    induction e using Sym2.ind with | _ u v =>
      intro he
      obtain ⟨hx, huz, hvz⟩ := mem_inside_pair.mp he
      by_cases hu : u ∈ m.U i
      · exact ⟨u, hu, v, hvz, rfl⟩
      by_cases hv : v ∈ m.U i
      · exact ⟨v, hv, u, huz, Sym2.eq_swap⟩
      have old {x : ℕ} (hz : x ∈ m.Z i) (hn : x ∉ m.U i) : ∃ a : Fin l, a < i ∧ x ∈ m.U a := by
        obtain ⟨a, ha, hxa⟩ := mem_Z.mp hz
        exact ⟨a, lt_of_le_of_ne ha (fun eq => hn (eq ▸ hxa)), hxa⟩
      obtain ⟨a, ha, hua⟩ := old huz hu
      obtain ⟨c, hc, hvc⟩ := old hvz hv
      change a.val < i.val at ha
      change c.val < i.val at hc
      let j : Fin l := ⟨i.val-1, (Nat.sub_le ..).trans_lt i.isLt⟩
      have hji : j.val+1 = i.val := by dsimp [j]; omega
      have hprev := hres j
      rw [hji] at hprev
      obtain ⟨hmem, hn⟩ := mem_sdiff.mp (hprev hx)
      have huj : u ∈ m.Z j := mem_Z.mpr ⟨a, (by change a.val ≤ i.val-1; omega), hua⟩
      have hvj : v ∈ m.Z j := mem_Z.mpr ⟨c, (by change c.val ≤ i.val-1; omega), hvc⟩
      exact False.elim (hn (mem_inside_pair.mpr ⟨hmem, huj, hvj⟩))

end EG184.Parking
