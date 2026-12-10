import Submission.SplitRich

/-! # Tightness of true marked mass in a complex one-column split

The two external geometric quotas are expressed on the actual finite marked family:
subquadratic on a fixed graph/graph/column triple, and small for true subfamilies
using one representative per identifier. With these inputs all but `ε n²` marks
are supported by `O(1)` *individual* positions. Arbitrary graph and column weights,
and arbitrary further repetitions of marks at a position, are allowed.
-/
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace Erdos104.SplitTable
open Finset
universe u v w z
variable {I J K E L : Type*} [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]

/-- At most one actual participating label per identifier. Distinct marks may
use the very same label. -/
def SectionOn (M : Finset E) (a : E→I) (l : I→L) : Prop :=
  ∀ e∈M, ∀ f∈M, l (a e) = l (a f) → a e = a f

def Table.RepQuota (F : Table I J K E) (q n : ℕ) : Prop :=
  ∀ S ⊆ F.M, SectionOn S F.a F.la → SectionOn S F.b F.lb → SectionOn S F.c F.x → q*S.card ≤ n^2

/-- One application of the three-fixed-directions bound. We use the sizes of
the full classes for a monotone uniform majorant, not the number of positions
or the multiplicity of an abstract affine coincidence. -/
def Table.ExactQuota (F : Table I J K E) (Q : ℕ → ℕ) : Prop :=
  ∀ i j x, (F.M.filter (fun e ↦ F.la (F.a e) = i ∧ F.lb (F.b e) = j ∧ F.x (F.c e) = x)).card ≤
    Q (wt F.A F.la i + wt F.B F.lb j + wt F.C F.x x)

private def codeAt (A : Finset I) (f : I → L) (y : L) (i : I) : ℕ :=
  if h : i ∈ grp A f y then ((grp A f y).equivFin ⟨i,h⟩).val else 0
private def code (A : Finset I) (f : I → L) (i : I) : ℕ := codeAt A f (f i) i

private theorem code_lt (A : Finset I) (f : I→L) {i : I} (hi : i∈A) : code A f i < wt A f (f i) := by
  have him : i ∈ grp A f (f i) := mem_filter.mpr ⟨hi,rfl⟩
  change codeAt A f (f i) i < (grp A f (f i)).card
  unfold codeAt; rw [dif_pos him]; exact ((grp A f (f i)).equivFin ⟨i,him⟩).isLt

private theorem code_inj (A : Finset I) (f : I→L) {i j : I} (hi : i∈A) (hj : j∈A)
    (hid : f i=f j) (hc : code A f i = code A f j) : i=j := by
  have hi' : i ∈ grp A f (f j) := mem_filter.mpr ⟨hi,hid⟩
  have hj' : j ∈ grp A f (f j) := mem_filter.mpr ⟨hj,rfl⟩
  unfold code at hc
  rw [hid] at hc
  simp only [codeAt,dif_pos hi',dif_pos hj'] at hc
  exact congrArg Subtype.val ((grp A f (f j)).equivFin.injective (Fin.ext hc))

/-- Partition into `L³` representative subfamilies, keeping actual marked edges. -/
theorem Table.bounded_reps (F : Table I J K E) {q L n : ℕ} (hL : 0<L)
    (hq : F.RepQuota (q*L^3) n) {S : Finset E} (hs : S ⊆ F.M) (hsmall : ∀ e∈S,
      wt F.A F.la (F.la (F.a e)) ≤ L ∧ wt F.B F.lb (F.lb (F.b e)) ≤ L ∧ wt F.C F.x (F.x (F.c e)) ≤ L) :
    q*S.card ≤ n^2 := by
  let ids (e : E) := (code F.A F.la (F.a e), code F.B F.lb (F.b e), code F.C F.x (F.c e))
  let V := range L ×ˢ range L ×ˢ range L
  have hcard : V.card = L^3 := by simp [V,pow_succ,Nat.mul_assoc]
  have hids (e : E) (he : e∈S) : ids e∈V := by
    obtain ⟨hA,hB,hC⟩ := hsmall e he
    exact mem_product.mpr ⟨mem_range.mpr ((code_lt _ _ (F.memA e (hs he))).trans_le hA),
      mem_product.mpr ⟨mem_range.mpr ((code_lt _ _ (F.memB e (hs he))).trans_le hB),
        mem_range.mpr ((code_lt _ _ (F.memC e (hs he))).trans_le hC)⟩⟩
  have hpart (t : ℕ×ℕ×ℕ) : (q*L^3)*(grp S ids t).card ≤ n^2 := by
    let G := grp S ids t
    have hG : G ⊆ F.M := (filter_subset ..).trans hs
    have hg {e f : E} (he : e∈G) (hf : f∈G) : ids e = ids f := (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm
    apply hq G hG
    · intro e he f hf h; exact code_inj _ _ (F.memA e (hG he)) (F.memA f (hG hf)) h (congrArg Prod.fst (hg he hf))
    · intro e he f hf h; exact code_inj _ _ (F.memB e (hG he)) (F.memB f (hG hf)) h (congrArg (Prod.fst ∘ Prod.snd) (hg he hf))
    · intro e he f hf h; exact code_inj _ _ (F.memC e (hG he)) (F.memC f (hG hf)) h (congrArg (Prod.snd ∘ Prod.snd) (hg he hf))
  have hsum := sum_le_sum (s := V) (fun t _ ↦ hpart t)
  change (∑ t ∈ V, q * L^3 * (S.filter (fun e ↦ ids e=t)).card) ≤ _ at hsum
  rw [← mul_sum, ← card_eq_sum_card_fiberwise hids] at hsum
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,hcard,mul_assoc,mul_left_comm] using
    (show q*S.card ≤ n^2 by
      apply Nat.le_of_mul_le_mul_left (c := L^3) _ (by positivity)
      simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,hcard,mul_assoc,mul_left_comm] using hsum)

private theorem comparable_sq {A B C R : ℕ} (ha : A ≤ R*C) (hb : B ≤ R*C) (hca : C ≤ R*A) (hcb : C ≤ R*B) :
    (A+B+C)^2 ≤ ((2*R+1)*R)^2 * (A*B) := by
  have h0 : A+B+C ≤ (2*R+1)*C := by nlinarith only [ha,hb]
  have h1 (X : ℕ) (hx : C ≤ R*X) : A+B+C ≤ ((2*R+1)*R)*X :=
    h0.trans ((Nat.mul_le_mul_left (2*R+1) hx).trans_eq (mul_assoc ..).symm)
  rw [sq]
  calc
    _ ≤ (((2*R+1)*R)*A)*(((2*R+1)*R)*B) := Nat.mul_le_mul (h1 A hca) (h1 B hcb)
    _ = _ := by ring

abbrev Table.wa (F : Table I J K E) (e : E) := wt F.A F.la (F.la (F.a e))
abbrev Table.wb (F : Table I J K E) (e : E) := wt F.B F.lb (F.lb (F.b e))
abbrev Table.wc (F : Table I J K E) (e : E) := wt F.C F.x (F.x (F.c e))

/-- Uniform fixed-class quota sums without a logarithmic loss when the three
weights are comparable. -/
theorem Table.balanced (F : Table I J K E) {q R H₀ n : ℕ} {Q : ℕ→ℕ} (hn : F.Size n)
    (hQ : F.ExactQuota Q) (hquota : ∀ t, H₀<t → (q*((2*R+1)*R)^2)*Q t ≤ t^2)
    {S : Finset E} (hs : S ⊆ F.M) (hbal : ∀ e∈S, H₀ < F.wc e ∧ F.wa e ≤ R*F.wc e ∧ F.wb e ≤ R*F.wc e ∧
      F.wc e ≤ R*F.wa e ∧ F.wc e ≤ R*F.wb e) : q*S.card ≤ n^2 := by
  let L₀ := F.A.image F.la ×ˢ F.B.image F.lb
  have hper {i j : ℙ} {e : E} (he : e∈grp S F.pair (i,j)) :
      q*(grp S F.pair (i,j)).card ≤ wt F.A F.la i * wt F.B F.lb j := by
    obtain ⟨heS,hepair⟩ := mem_filter.mp he
    let C := F.wc e
    let A := wt F.A F.la i
    let B := wt F.B F.lb j
    have hinc : grp S F.pair (i,j) ⊆ F.M.filter (fun f ↦ F.la (F.a f)=i ∧ F.lb (F.b f)=j ∧ F.x (F.c f)=F.x (F.c e)) := by
      intro f hf; obtain ⟨hfS,hfij⟩ := mem_filter.mp hf
      have hfe := Prod.ext_iff.mp (hfij.trans hepair.symm)
      have hp := F.same_pos (hs heS) (hs hfS) hfe.1 hfe.2
      exact mem_filter.mpr ⟨hs hfS,(Prod.ext_iff.mp hfij).1,(Prod.ext_iff.mp hfij).2,
        (F.onC f (hs hfS)).symm.trans ((congrArg Prod.fst hp).trans (F.onC e (hs heS)))⟩
    have hQ' : (grp S F.pair (i,j)).card ≤ Q (A+B+C) := (card_le_card hinc).trans (hQ ..)
    obtain ⟨hc,ha,hb,hca,hcb⟩ := hbal e heS
    obtain ⟨hi,hj⟩ := Prod.ext_iff.mp hepair
    change F.la (F.a e) = i at hi; change F.lb (F.b e) = j at hj
    dsimp only [Table.wa,Table.wb] at ha hb hca hcb
    rw [hi] at ha hca; rw [hj] at hb hcb
    have hpos : 0 < ((2*R+1)*R)^2 := by
      have hc0 : 0<C := Nat.zero_lt_of_lt hc
      by_cases hr:R=0
      · simp [hr] at hca; exact (hc0.ne' hca).elim
      · positivity
    apply Nat.le_of_mul_le_mul_left (c := ((2*R+1)*R)^2) _ hpos
    calc
      _ = (q*((2*R+1)*R)^2)*(grp S F.pair (i,j)).card := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hQ'
      _ ≤ (A+B+C)^2 := hquota _ (by dsimp only [C]; omega)
      _ ≤ _ := comparable_sq ha hb hca hcb
  have hsum : ∑ t ∈ L₀, q*(grp S F.pair t).card ≤ ∑ t ∈ L₀, wt F.A F.la t.1 * wt F.B F.lb t.2 := by
    refine sum_le_sum (fun ⟨i,j⟩ _ ↦ ?_)
    by_cases hh : (grp S F.pair (i,j)).Nonempty
    · obtain ⟨e,he⟩ := hh; exact hper he
    · simp [not_nonempty_iff_eq_empty.mp hh]
  have hmap : ∀ e∈S, F.pair e∈L₀ := fun e he ↦ mem_product.mpr
    ⟨mem_image_of_mem _ (F.memA e (hs he)),mem_image_of_mem _ (F.memB e (hs he))⟩
  rw [← mul_sum, show ∑ t ∈ L₀, (grp S F.pair t).card = S.card from (card_eq_sum_card_fiberwise hmap).symm,
    sum_product] at hsum
  simpa only [← mul_sum, sum_wt,← sum_mul,sq] using
    (show q*S.card ≤ n*n by
      simp only [← mul_sum, sum_wt,← sum_mul] at hsum
      exact hsum.trans (Nat.mul_le_mul hn.1 hn.2.1))

private theorem union_budget {m q b : ℕ} (S : Finset E) (V : Fin m → Finset E)
    (hcover : ∀ e∈S, ∃ i, e∈V i) (hb : ∀ i, q*(V i).card ≤ b) : q*S.card ≤ m*b := by
  classical
  have hs : S ⊆ univ.biUnion V := fun e he ↦ by
    obtain ⟨i,hi⟩ := hcover e he; exact mem_biUnion.mpr ⟨i,mem_univ _,hi⟩
  have hh := (card_le_card hs).trans (card_biUnion_le ..)
  refine (Nat.mul_le_mul_left _ hh).trans ?_
  rw [mul_sum]
  exact (sum_le_sum (fun i _ ↦ hb i)).trans_eq (by simp)

/-- **Finite split tightness.** For every target accuracy `1/h`, given an arbitrary
subquadratic uniform quota `Q` in the exact-graph/graph/column case, choose the
requested representative quota `q₀` and the list size bound `J₀` before seeing the
chart, types of labels, or its size `n`. If the two quotas hold on this chart,
at most `n²/h` genuine marks lie outside at most `J₀` *individual* occupied positions.
-/
theorem split_tight (d h : ℕ) (Q : ℕ→ℕ) (hQ : ∀ j : ℕ, ∃ H₀ : ℕ, ∀ t, H₀<t → j*Q t ≤ t^2) :
    ∃ q₀ J₀ : ℕ, ∀ (I : Type u) (J : Type v) (K : Type w) (E : Type z)
      [DecidableEq I] [DecidableEq J] [DecidableEq K]
      (F : Table I J K E) (n : ℕ), 0<n → F.Caps d → F.Size n → F.RepQuota q₀ n → F.ExactQuota Q →
      ∃ P ⊆ F.M.image F.p, P.card ≤ J₀ ∧ h*(F.M.filter (fun e ↦ F.p e ∉ P)).card ≤ n^2 := by
  let q := 6*h
  obtain ⟨Ra,Ja,hRapos,ha⟩ := heavy_column.{u,v,w,z} d q
  obtain ⟨Rb,Jb,hRbpos,hb⟩ := heavy_column.{v,u,w,z} d q
  let R := Ra+Rb+q*(d+1)+1
  have hRa : Ra≤R := by dsimp [R]; omega
  have hRb : Rb≤R := by dsimp [R]; omega
  have hRq : q*(d+1)≤R := by dsimp [R]; omega
  have hrp : 0<R := hRapos.trans_le hRa
  obtain ⟨H₀,hH⟩ := hQ (q*((2*R+1)*R)^2)
  let L := R*H₀+H₀+1
  have hL : 0<L := Nat.succ_pos _
  refine ⟨q*L^3,Ja+Jb,fun I J K E _ _ _ F n hnp hd hn hrep hfix ↦ ?_⟩
  obtain ⟨Pa,hPa,hA⟩ := ha I J K E F n hnp hd hn
  obtain ⟨Pb,hPb,hB⟩ := hb J I K E F.swap n hnp hd.swap hn.swap
  let P := (Pa∪Pb)∩(F.M.image F.p)
  let S := F.M.filter (fun e ↦ F.p e∉P)
  have hs : S ⊆ F.M := filter_subset ..
  have hoff {e : E} (he : e∈S) : F.p e ∉ Pa ∧ F.p e ∉ Pb := by
    have hz : F.p e ∉ Pa ∪ Pb := fun hm ↦ (mem_filter.mp he).2 (mem_inter.mpr ⟨hm,mem_image_of_mem _ (hs he)⟩)
    simpa only [mem_union,not_or] using hz
  refine ⟨P,inter_subset_right, (card_le_card inter_subset_left).trans ((card_union_le ..).trans (Nat.add_le_add hPa hPb)),?_⟩
  let A := F.wa
  let B := F.wb
  let C := F.wc
  let bal (e : E) : Prop := A e ≤ R*C e ∧ B e ≤ R*C e ∧ C e ≤ R*A e ∧ C e ≤ R*B e
  let p₁ (e : E) : Prop := R*C e ≤ A e
  let p₂ (e : E) : Prop := R*C e ≤ B e
  let p₃ (e : E) : Prop := R*A e ≤ C e
  let p₄ (e : E) : Prop := R*B e ≤ C e
  let p₅ (e : E) : Prop := bal e ∧ C e ≤ H₀
  let p₆ (e : E) : Prop := bal e ∧ H₀ < C e
  let V := ![S.filter p₁, S.filter p₂, S.filter p₃, S.filter p₄, S.filter p₅, S.filter p₆]
  have hcov (e : E) (he : e∈S) : ∃ i, e∈V i := by
    by_cases h₁ : p₁ e
    · exact ⟨0,mem_filter.mpr ⟨he,h₁⟩⟩
    by_cases h₂ : p₂ e
    · exact ⟨1,mem_filter.mpr ⟨he,h₂⟩⟩
    by_cases h₃ : p₃ e
    · exact ⟨2,mem_filter.mpr ⟨he,h₃⟩⟩
    by_cases h₄ : p₄ e
    · exact ⟨3,mem_filter.mpr ⟨he,h₄⟩⟩
    have hbal : bal e := ⟨Nat.le_of_lt (Nat.lt_of_not_ge h₁),Nat.le_of_lt (Nat.lt_of_not_ge h₂),
      Nat.le_of_lt (Nat.lt_of_not_ge h₃),Nat.le_of_lt (Nat.lt_of_not_ge h₄)⟩
    rcases le_or_gt (C e) H₀ with hc | hc
    · exact ⟨4,mem_filter.mpr ⟨he,hbal,hc⟩⟩
    · exact ⟨5,mem_filter.mpr ⟨he,hbal,hc⟩⟩
  have scale (v : ℕ) (hv : R*v ≤ d*n^2) : q*v ≤ n^2 := by
    apply Nat.le_of_mul_le_mul_left (c := d+1) _ (Nat.succ_pos _)
    calc
      _ = (q*(d+1))*v := by ring
      _ ≤ R*v := Nat.mul_le_mul_right _ hRq
      _ ≤ d*n^2 := hv
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hv (i : Fin 6) : q*(V i).card ≤ n^2 := by
    fin_cases i
    · exact scale _ (F.heavy_graph hd hn ((filter_subset p₁ S).trans hs) hrp (fun _ he ↦ (mem_filter.mp he).2))
    · exact scale _ (F.swap.heavy_graph hd.swap hn.swap ((filter_subset p₂ S).trans hs) hrp (fun _ he ↦ (mem_filter.mp he).2))
    · apply hA _ ((filter_subset p₃ S).trans hs) (fun e he ↦ (hoff (mem_filter.mp he).1).1)
      intro e he; exact (Nat.mul_le_mul_right _ hRa).trans (mem_filter.mp he).2
    · apply hB _ ((filter_subset p₄ S).trans hs) (fun e he ↦ (hoff (mem_filter.mp he).1).2)
      intro e he; exact (Nat.mul_le_mul_right _ hRb).trans (mem_filter.mp he).2
    · apply F.bounded_reps hL hrep ((filter_subset p₅ S).trans hs)
      intro e he
      obtain ⟨hb',hc⟩ := (mem_filter.mp he).2
      have hRL : R * C e ≤ L := (Nat.mul_le_mul_left _ hc).trans (by dsimp [L]; omega)
      exact ⟨hb'.1.trans hRL,hb'.2.1.trans hRL,hc.trans (by dsimp [L]; omega)⟩
    · apply F.balanced hn hfix hH ((filter_subset p₆ S).trans hs)
      intro e he
      exact ⟨(mem_filter.mp he).2.2,(mem_filter.mp he).2.1⟩
  have H := union_budget S V hcov hv
  apply Nat.le_of_mul_le_mul_left (c := 6) _ (by decide)
  simpa only [q,mul_assoc] using H

end Erdos104.SplitTable
