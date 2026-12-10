import Submission.Proof.SecantZoomMode

/-! # The full-list tail bound and absorption
Missing lines are counted with their physical multiplicities. The off-point
bound uses full lists; the comparison child may have a *smaller* actual list.
-/
namespace SecantZoom
noncomputable section
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Grid
variable (G : Grid)

theorem full_sub (L : Lists) (u : Pt) : (G.full L u).Sub L := ⟨filter_subset ..,filter_subset ..,filter_subset ..⟩
theorem Trans.mono {G : Grid} {L K : Lists} (h : G.Trans L) (hs : K.Sub L) : G.Trans K := fun a ha b hb => h a (hs.1 ha) b (hs.2.1 hb)
theorem trans_of_sector {G : Grid} {L : Lists} (h : Sector G.l L) : G.Trans L :=
  let ⟨_,_,hp⟩ := h; fun a ha b hb => (hp a ha b hb).1

def tail (L K : Lists) : ℝ := max (max (1-(K.a.card:ℝ)/L.a.card) (1-(K.b.card:ℝ)/L.b.card)) (1-(K.c.card:ℝ)/L.c.card)

theorem tail_spec {L K : Lists} (hw : 0 < L.W) (hs : K.Sub L) : 0 ≤ tail L K ∧ tail L K ≤ 1 ∧ Heavy L K (tail L K) ∧
    ∀ {s}, Heavy L K s → tail L K ≤ s := by
  obtain ⟨ha,hb,hc⟩ := positive_lists hw
  have pos {S : Finset ℂ} (hh : S.Nonempty) : (0:ℝ) < S.card := by exact_mod_cast hh.card_pos
  have sp {S T : Finset ℂ} (hS : S.Nonempty) (h : T ⊆ S) : 0 ≤ 1-(T.card:ℝ)/S.card ∧ 1-(T.card:ℝ)/S.card ≤ 1 := by
    constructor
    · apply sub_nonneg.mpr; apply (div_le_one (pos hS)).mpr; exact_mod_cast card_le_card h
    · linarith [div_nonneg (Nat.cast_nonneg T.card) (pos hS).le]
  have iff' {S T : Finset ℂ} (hS : S.Nonempty) (s : ℝ) : 1-(T.card:ℝ)/S.card ≤ s ↔ (1-s)*S.card ≤ T.card := by
    rw [sub_le_comm,le_div_iff₀ (pos hS)]
  obtain ⟨a,a'⟩ := sp ha hs.1; obtain ⟨_,b'⟩ := sp hb hs.2.1; obtain ⟨_,c'⟩ := sp hc hs.2.2
  refine ⟨a.trans ((le_max_left ..).trans (le_max_left ..)),max_le (max_le a' b') c',
    ⟨(iff' ha _).mp ((le_max_left ..).trans (le_max_left ..)),(iff' hb _).mp ((le_max_right ..).trans (le_max_left ..)),(iff' hc _).mp (le_max_right ..)⟩,?_⟩
  intro s hh; exact max_le (max_le ((iff' ha s).mpr hh.1) ((iff' hb s).mpr hh.2.1)) ((iff' hc s).mpr hh.2.2)

theorem drop {L K : Lists} (hw : 0 < L.W) (hs : K.Sub L) : (2/3:ℝ)*tail L K*L.W ≤ L.W-K.W := by
  obtain ⟨sn,s1,_⟩ := tail_spec hw hs
  let s := tail L K
  have hprod : (K.prod:ℝ) ≤ (1-s)*L.prod := by
    obtain ⟨ha,hb,hc⟩ := positive_lists hw
    have pos {S : Finset ℂ} (hh : S.Nonempty) : (S.card:ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hh.card_pos
    have aa : (K.a.card:ℝ) ≤ L.a.card := by exact_mod_cast card_le_card hs.1
    have bb : (K.b.card:ℝ) ≤ L.b.card := by exact_mod_cast card_le_card hs.2.1
    have cc : (K.c.card:ℝ) ≤ L.c.card := by exact_mod_cast card_le_card hs.2.2
    dsimp [s,tail,Lists.prod]; push_cast
    have e (m n x y : ℝ) (hn : n ≠ 0) : (1-(1-m/n))*(n*x*y)=m*x*y := by field_simp; ring
    simp only [max_def]; split <;> split <;> first
      | rw [e _ _ _ _ (pos ha)]; gcongr
      | rw [mul_comm (L.a.card:ℝ) (L.b.card:ℝ),e _ _ _ _ (pos hb),mul_comm (K.b.card:ℝ) (L.a.card:ℝ)]; gcongr
      | rw [show (L.a.card:ℝ)*L.b.card*L.c.card=L.c.card*L.a.card*L.b.card by ring,e _ _ _ _ (pos hc),show (K.c.card:ℝ)*L.a.card*L.b.card=L.a.card*L.b.card*K.c.card by ring]; gcongr
  have prod2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hprod 2
  have wbound : K.W ≤ (1-2*s/3)*L.W := by
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (mul_nonneg (by dsimp [s]; linarith) hw.le)
    rw [Lists.cube,mul_pow,Lists.cube]; apply prod2.trans; rw [mul_pow]; gcongr
    nlinarith only [mul_nonneg (sq_nonneg s) (show 0 ≤ 9-8*s by dsimp [s]; linarith)]
  dsimp [s] at wbound; linarith

private theorem paired {K L : Lists} {s : ℝ} (hs : 0 ≤ s) (h : (K.prod:ℝ) ≤ s^2*L.prod) : K.W ≤ s*rt s*L.W := by
  apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (mul_nonneg (mul_nonneg hs (rt_nn hs)) L.W_nonneg)
  rw [mul_pow,mul_pow,Lists.cube,Lists.cube,rt_cube hs]; exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2).trans_eq (by ring)

/-- Hölder with two tail lists. No point other than `u` can share a line
through `u` in two distinct slots, even if many labels give the same line. -/
theorem off_point {L : Lists} (ht : G.Trans L) (hw : 0 < L.W) (u : Pt) (U : Finset Pt) :
    let s := tail L (G.full L u)
    ∑ v ∈ U.erase u, (G.full L v).W ≤ 3*s*rt s*L.W := by
  let K := G.full L u
  let s := tail L K
  let A := L.a \ K.a; let B := L.b \ K.b; let C := L.c \ K.c
  let AB : Lists := ⟨A,B,L.c⟩; let AC : Lists := ⟨A,L.b,C⟩; let BC : Lists := ⟨L.a,B,C⟩
  have sub := G.full_sub L u
  obtain ⟨sn,_,hh,_⟩ := tail_spec hw sub
  have bound {X Y : Finset ℂ} (h : Y ⊆ X) (h' : (1-s)*X.card ≤ Y.card) : ((X \ Y).card:ℝ) ≤ s*X.card := by
    rw [card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]; linarith
  have ab : (A.card:ℝ) ≤ s*L.a.card := bound sub.1 hh.1
  have bb : (B.card:ℝ) ≤ s*L.b.card := bound sub.2.1 hh.2.1
  have cb : (C.card:ℝ) ≤ s*L.c.card := bound sub.2.2 hh.2.2
  have b1 : AB.W ≤ s*rt s*L.W := by apply paired sn; dsimp [AB,Lists.prod]; push_cast; rw [show s^2*((L.a.card:ℝ)*L.b.card*L.c.card)=(s*L.a.card)*(s*L.b.card)*L.c.card by ring]; gcongr
  have b2 : AC.W ≤ s*rt s*L.W := by apply paired sn; dsimp [AC,Lists.prod]; push_cast; rw [show s^2*((L.a.card:ℝ)*L.b.card*L.c.card)=(s*L.a.card)*L.b.card*(s*L.c.card) by ring]; gcongr
  have b3 : BC.W ≤ s*rt s*L.W := by apply paired sn; dsimp [BC,Lists.prod]; push_cast; rw [show s^2*((L.a.card:ℝ)*L.b.card*L.c.card)=L.a.card*(s*L.b.card)*(s*L.c.card) by ring]; gcongr
  have each (v : Pt) (hv : v ≠ u) : (G.full L v).W ≤ (G.full AB v).W + (G.full AC v).W + (G.full BC v).W := by
    let M := G.full L v
    have ma : M.a ⊆ A ∨ (∃ a ∈ M.a, a ∈ K.a) := by by_contra! h; exact h.1 (fun a ha => mem_sdiff.mpr ⟨(G.full_sub L v).1 ha,h.2 a ha⟩)
    have mb : M.b ⊆ B ∨ (∃ b ∈ M.b, b ∈ K.b) := by by_contra! h; exact h.1 (fun b hb => mem_sdiff.mpr ⟨(G.full_sub L v).2.1 hb,h.2 b hb⟩)
    have mc : M.c ⊆ C ∨ (∃ c ∈ M.c, c ∈ K.c) := by by_contra! h; exact h.1 (fun c hc => mem_sdiff.mpr ⟨(G.full_sub L v).2.2 hc,h.2 c hc⟩)
    have abne {a b} (ha : a ∈ M.a) (hau : a ∈ K.a) (hb : b ∈ M.b) (hbu : b ∈ K.b) : False := by
      have ne := ht _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1
      have ev := (G.ab_iff (p:=(a,b)) ne).mpr ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩
      exact hv (ev.symm.trans ((G.ab_iff ne).mpr ⟨(mem_filter.mp hau).2,(mem_filter.mp hbu).2⟩))
    have vc {c} (hc : c ∈ M.c) (hcu : c ∈ K.c) : v.1 = u.1 := (mem_filter.mp hc).2.symm.trans (mem_filter.mp hcu).2
    have acne {a c} (ha : a ∈ M.a) (hau : a ∈ K.a) (hc : c ∈ M.c) (hcu : c ∈ K.c) : False := by
      have eq := vc hc hcu; exact hv (Prod.ext eq ((mem_filter.mp ha).2.symm.trans ((congrArg (G.A a) eq).trans (mem_filter.mp hau).2)))
    have bcne {b c} (hb : b ∈ M.b) (hbu : b ∈ K.b) (hc : c ∈ M.c) (hcu : c ∈ K.c) : False := by
      have eq := vc hc hcu; exact hv (Prod.ext eq ((mem_filter.mp hb).2.symm.trans ((congrArg (G.B b) eq).trans (mem_filter.mp hbu).2)))
    have small : (M.a ⊆ A ∧ M.b ⊆ B) ∨ (M.a ⊆ A ∧ M.c ⊆ C) ∨ (M.b ⊆ B ∧ M.c ⊆ C) := by
      rcases ma with a|⟨i,hi,hj⟩ <;> rcases mb with b|⟨j,hb,hk⟩ <;> rcases mc with c|⟨k,hc,hl⟩ <;> first | exact Or.inl ⟨a,b⟩ | exact Or.inr (Or.inl ⟨a,c⟩) | exact Or.inr (Or.inr ⟨b,c⟩) | exact (abne hi hj hb hk).elim | exact (acne hi hj hc hl).elim | exact (bcne hb hk hc hl).elim
    have incl {X Y : Finset ℂ} {p : ℂ → Prop} (h : X.filter p ⊆ Y) : X.filter p ⊆ Y.filter p := fun _ hi => mem_filter.mpr ⟨h hi,(mem_filter.mp hi).2⟩
    rcases small with ⟨a,b⟩|⟨a,c⟩|⟨b,c⟩
    · have := Lists.W_mono (L:=M) (K:=G.full AB v) ⟨incl a,incl b,Subset.rfl⟩; linarith [(G.full AC v).W_nonneg,(G.full BC v).W_nonneg]
    · have := Lists.W_mono (L:=M) (K:=G.full AC v) ⟨incl a,Subset.rfl,incl c⟩; linarith [(G.full AB v).W_nonneg,(G.full BC v).W_nonneg]
    · have := Lists.W_mono (L:=M) (K:=G.full BC v) ⟨Subset.rfl,incl b,incl c⟩; linarith [(G.full AB v).W_nonneg,(G.full AC v).W_nonneg]
  have h := sum_le_sum (s:=U.erase u) (fun v hv => each v (mem_erase.mp hv).1)
  simp only [sum_add_distrib] at h
  have h1 := G.sum_full AB (ht.mono ⟨sdiff_subset,sdiff_subset,Subset.rfl⟩) (U.erase u)
  have h2 := G.sum_full AC (ht.mono ⟨sdiff_subset,Subset.rfl,sdiff_subset⟩) (U.erase u)
  have h3 := G.sum_full BC (ht.mono ⟨Subset.rfl,sdiff_subset,sdiff_subset⟩) (U.erase u)
  change _ ≤ 3*s*rt s*L.W; linarith
end Grid
end
end SecantZoom
