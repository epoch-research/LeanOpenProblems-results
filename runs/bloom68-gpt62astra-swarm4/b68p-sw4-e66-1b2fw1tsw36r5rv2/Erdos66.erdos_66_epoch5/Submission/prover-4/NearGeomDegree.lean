import Submission.NearGeomBase

/-! Count actual incidences by reading physical prefixes from low to high. -/
noncomputable section
namespace Erdos66.Geom
open Finset

lemma pref_shrink {q : ℕ → ℕ} {f g : ℕ} {z w : ℕ × ℕ} (h : f ≤ g)
    (e : pref q g z = pref q g w) : pref q f z = pref q f w :=
  Prod.ext (Nat.ModEq.of_dvd (P_dvd h) (congrArg Prod.fst e))
    (Nat.ModEq.of_dvd (P_dvd h) (congrArg Prod.snd e))

/-- The branch bound is charged once for each reached prefix, not for each path
or choice of carry separately. An empty or overlapping guarded interval costs no factor. -/
lemma prefix_tree {q : ℕ → ℕ} {X : Finset (ℕ × ℕ)} {L H C B : ℕ}
    (hbase : (X.image (pref q L)).card ≤ C)
    (hbranch : ∀ f, L ≤ f → f < H → ∀ z ∈ X, ∃ D : Finset (ℕ × ℕ), D.card ≤ B ∧
      ∀ w ∈ X, pref q f w = pref q f z → digs q f w ∈ D)
    (hterm : Set.InjOn (pref q (L + (H-L))) ↑X) : X.card ≤ C * B^(H-L) := by
  classical
  have ih (k) (hk : k ≤ H-L) : (X.image (pref q (L+k))).card ≤ C * B^k := by
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      let f := L+k
      let S := X.image (pref q f)
      let D := fun p => (X.filter (fun w => pref q f w = p)).image (digs q f)
      let N := fun (p : ℕ × ℕ) => (D p).image (fun d => (p.1+P q f*d.1,p.2+P q f*d.2))
      have hN (p) (hp : p ∈ S) : (N p).card ≤ B := by
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
        obtain ⟨T,hT,hmem⟩ := hbranch f (by dsimp [f]; omega) (by dsimp [f]; omega) z hz
        apply card_image_le.trans ((card_le_card ?_).trans hT)
        intro d hd
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hd
        exact hmem w (mem_filter.mp hw).1 (mem_filter.mp hw).2
      have hsub : X.image (pref q (f+1)) ⊆ S.biUnion N := by
        intro p hp; obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
        refine mem_biUnion.mpr ⟨_, mem_image_of_mem _ hw, mem_image.mpr ⟨digs q f w,
          mem_image_of_mem _ (mem_filter.mpr ⟨hw,rfl⟩),?_⟩⟩
        exact Prod.ext (mod_P_succ _ _ _).symm (mod_P_succ _ _ _).symm
      calc
        _ ≤ _ := card_le_card hsub
        _ ≤ ∑ p ∈ S, (N p).card := card_biUnion_le
        _ ≤ S.card * B := by simpa [nsmul_eq_mul] using S.sum_le_card_nsmul _ _ hN
        _ ≤ _ := by rw [pow_succ,←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (ih (by omega))
  rw [←card_image_of_injOn hterm]; exact ih _ le_rfl

namespace Layout
variable {A : Layout} {s t n : ℕ}

/-- The first code class on the *whole* local fiber at this actual incoming carry. -/
def classAt (A : Layout) (f n : ℕ) (z : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (A.fiber f (digit A.K f z.1) (digit A.K f z.2) (digit A.M f n) (carry A.M f z)).filter
    fun d => A.code f (digit A.K f z.1) d.1 = A.code f (digit A.K f z.1) (digit A.M f z.1)

lemma Near.labels_of_pref (h : A.Near s t) {f g : ℕ} {w z : ℕ × ℕ}
    (hf : f < max (A.hi s) (A.hi t)) (hg : A.lowEd s ≤ g)
    (ep : pref A.M g w = pref A.M g z) : digs A.K f w = digs A.K f z := by
  have hd := h.tag_dvd hf (g:=g) (by have := h.ws; unfold lowEd at hg; omega)
  exact Prod.ext (digit_eq_of_mod hd (congrArg Prod.fst ep)) (digit_eq_of_mod hd (congrArg Prod.snd ep))

lemma carry_of_pref {q : ℕ → ℕ} {f : ℕ} {w z : ℕ × ℕ} (ep : pref q f w = pref q f z) :
    carry q f w = carry q f z := congrArg (fun p : ℕ × ℕ => (p.1+p.2)/P q f) ep

/-- General reconstruction, usable also on a restricted pool. Only reached classes
need be bounded. Each hidden first-endpoint digit lies in the common active interval. -/
theorem left_reconstruct (h : A.Near s t) {X : Finset (ℕ × ℕ)} (he : X ⊆ A.edges s t n)
    (v : Key) (hv : ∀ z ∈ X, A.keyAt s z.1 = v) (B : ℕ)
    (hb : ∀ f, A.lowEd s ≤ f → f < A.highEd s → ∀ z ∈ X, (A.classAt f n z).card ≤ B) :
    X.card ≤ B^(A.highEd s-A.lowEd s) := by
  classical
  let L := A.lowEd s
  let H := A.highEd s
  suffices X.card ≤ 1*B^(H-L) by simpa only [one_mul] using this
  apply prefix_tree (q:=A.M)
  · apply card_le_one.mpr
    intro p hp r hr
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hp; obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
    have ha : w.1 % P A.M L = z.1 % P A.M L := congrArg Key.bottom ((hv _ hw).trans (hv _ hz).symm)
    exact Prod.ext ha (Nat.ModEq.add_left_cancel ha (by rw [(A.mem_edges.mp (he hw)).1,(A.mem_edges.mp (he hz)).1]))
  · intro f hl hr z hz; refine ⟨A.classAt f n z,hb f hl hr z hz,?_⟩
    have hf := h.hidden_common hl hr
    intro w hw ep
    obtain ⟨ei,ej⟩ := Prod.ext_iff.mp (h.labels_of_pref (lt_of_lt_of_le hf.1.2 (le_max_left ..)) hl ep)
    change digit A.K f w.1 = digit A.K f z.1 at ei
    change digit A.K f w.2 = digit A.K f z.2 at ej
    have hm := digs_mem_fiber (he hw) hf
    rw [ei,ej,carry_of_pref ep] at hm
    have ek := congrArg (fun k : Key => k.code f) ((hv _ hw).trans (hv _ hz).symm)
    simp only [code_active hf.1,ei] at ek
    exact mem_filter.mpr ⟨hm,ek⟩
  · intro w hw z hz ep
    have ep' := pref_shrink (show H ≤ L+(H-L) by omega) ep
    have et : w.1 / P A.M H = z.1 / P A.M H := congrArg Key.top ((hv _ hw).trans (hv _ hz).symm)
    have eb : w.1 % P A.M H = z.1 % P A.M H := congrArg Prod.fst ep'
    have ea : w.1=z.1 := by simpa only [Nat.mod_add_div] using congrArg₂ (fun a b => a+P A.M H*b) eb et
    have ew := (A.mem_edges.mp (he hw)).1; have ez := (A.mem_edges.mp (he hz)).1
    exact Prod.ext ea (by omega)

/-- Uniform local degree assumption, directly supplied by `GuardedCell.degree_le_four`. -/
def CellDegree (A : Layout) (B : ℕ) := ∀ f i j d c α, c ≤ 1 →
    ((A.fiber f i j d c).filter (fun z => A.code f i z.1 = α)).card ≤ B

open Classical in
theorem left_degree (h : A.Near s t) (hb : A.CellDegree 4) (v : Key) :
    ((A.edges s t n).filter (fun z => A.keyAt s z.1 = v)).card ≤ 4^(A.highEd s-A.lowEd s) :=
  left_reconstruct h (filter_subset _ _) v (fun _ hz => (mem_filter.mp hz).2) 4
    (fun _ _ _ _ _ => hb _ _ _ _ _ _ (carry_le_one A.hM _ _))

open Classical in
theorem left_good_degree (h : A.Near s t) (v : Key) :
    ((A.goodEdges s t n).filter (fun z => A.keyAt s z.1 = v)).card ≤ 1 := by
  apply (left_reconstruct h (fun _ hz => (A.mem_goodEdges.mp (mem_filter.mp hz).1).1) v
    (fun _ hz => (mem_filter.mp hz).2) 1 ?_).trans (by simp)
  intro f hl hr z hz
  exact ((A.mem_goodEdges.mp (mem_filter.mp hz).1).2 f (h.hidden_common hl hr)).1

open Classical in
theorem right_degree (h : A.Near s t) (hb : A.CellDegree 4) (v : Key) :
    ((A.edges s t n).filter (fun z => A.keyAt t z.2 = v)).card ≤ 4^(A.highEd t-A.lowEd t) := by
  refine (card_le_card_of_injOn Prod.swap ?_ Prod.swap_injective.injOn).trans (left_degree h.symm hb v (n:=n))
  intro z hz; exact mem_filter.mpr ⟨swap_edges.mpr (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩

open Classical in
theorem right_good_degree (h : A.Near s t) (v : Key) :
    ((A.goodEdges s t n).filter (fun z => A.keyAt t z.2 = v)).card ≤ 1 := by
  refine (card_le_card_of_injOn Prod.swap ?_ Prod.swap_injective.injOn).trans (left_good_degree h.symm v (n:=n))
  intro z hz; obtain ⟨hg,hv⟩ := mem_filter.mp hz; obtain ⟨he,hg⟩ := A.mem_goodEdges.mp hg
  exact mem_filter.mpr ⟨A.mem_goodEdges.mpr ⟨swap_edges.mpr he,swap_good.mpr hg⟩,hv⟩

end Layout
end Erdos66.Geom
