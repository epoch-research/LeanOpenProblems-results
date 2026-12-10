import Submission.Proof66.Work66.ChartControl
import Submission.Proof66.Work66.MeanCalibrate
import Submission.Proof66.Work66.QuadraticCalibrate

/-! Stage hypotheses in terms of ordinary signed palettte sums and the protected-slot
collision bound, and their implication for the normalized complete-word means. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Filter Finset
open scoped Classical Topology
namespace E66.Layout
variable (L : Layout)

/-- Physical root table separates into two signs and a bounded term at the ordinary label sum. -/
def RootSplit (X : ℕ→ℕ→ℝ) (i j : ℕ) : Prop := ∀ s ∈ L.active i ∩ L.active j,
  ∀ sx < (L.slot s).p, ∀ sy < (L.slot s).p, ∃ eta : ℕ→ℝ,
    (∀ H<L.J i+L.J j, |eta H|≤1) ∧ ∀ u<L.J i, ∀ v<L.J j,
      (((L.slot s).roots u v sx sy).card:ℝ) = 1+X s u*X s v*eta (u+v)

/-- Modular complementary signed sum. The first two clauses specify `pairs` uniquely
    and allow the sign factory to supply its own definition without conversion of indices. -/
def CyclicTest (X : ℕ→ℕ→ℝ) (i j n : ℕ) (ε : ℝ) : Prop := ∃ pairs : Finset (ℕ×ℕ),
    (∀ u v, (u,v)∈pairs ↔ u<L.J i ∧ v<L.J j ∧ (u+v)%L.J i=n%L.J i) ∧
    ∀ S : Finset ℕ, S ⊆ L.active i → ∀ eta : ℕ→ℕ→ℝ, (∀ s∈S, ∀ H<L.J i+L.J j, |eta s H|≤1) →
      |(∑ z ∈ pairs, ∏ s ∈ S,(1+X s z.1*X s z.2*eta s (z.1+z.2)))-(L.J j:ℝ)| ≤ ε * L.J j

/-- Counts of the local protection theorem on each true field target, for a palette `K`
    large enough to include the stage labels.  `R` bounds bad left labels per ordinary sum. -/
def MaskCap (K : ℕ→ℕ) (R i j : ℕ) : Prop := ∀ s ∈ L.active i ∩ L.active j,
  L.J j ≤ K s ∧
  (∀ u < L.J i, ∀ v < L.J j, ∀ sx < (L.slot s).p, ∀ sy < (L.slot s).p,
    ((L.slot s).roots u v sx sy).card ≤ 2) ∧
  ∀ H < L.J i+L.J j, ∀ sx < (L.slot s).p, ∀ sy < (L.slot s).p,
    ((range (K s)).filter (fun u=>u≤H ∧ H-u<K s ∧ ¬(L.slot s).regular u (H-u) sx sy)).card ≤ R

/-- Primitive finite-field and scale requirements, only beyond a finite initial segment. -/
structure NearInputs (K : ℕ→ℕ) (X : ℕ→ℕ→ℝ) (R : ℕ→ℕ) : Prop where
  tags : ∀ᶠ j in atTop, ∀i∈nearIdx j,
    L.bot i≤L.bot j ∧ L.J i∣L.J j ∧ L.J j≤2*L.J i ∧ L.J j ∣ L.M (L.pairBase i j)
  guards : ∀ ε>(0:ℝ), ∀ᶠ j in atTop, ∀i∈nearIdx j,
    2*(L.J j:ℝ)/L.M (L.pairBase i j) ≤ ε ∧ L.pairGuard i j ≤ ε
  split : ∀ᶠ j in atTop, ∀i∈nearIdx j, L.RootSplit X i j
  cyclic : ∀ ε>(0:ℝ), ∀ᶠ j in atTop, ∀i∈nearIdx j, ∀ n∈L.targets j, L.CyclicTest X i j n ε
  cap : ∀ᶠ j in atTop, ∀i∈nearIdx j, L.MaskCap K (R j) i j
  ratio : ∀ᶠ j in atTop, 12*10^7*(L.width j:ℝ)*(R j:ℝ)*2^(L.width j)/L.J j ≤ L.rareRate j

lemma mem_near_le {i j : ℕ} (h : i∈nearIdx j) : i≤j := Nat.lt_succ_iff.mp (mem_Ico.mp h).2

lemma value_of_split {X : ℕ→ℕ→ℝ} {i j n : ℕ} {ε : ℝ}
    (hij : i≤j) (hbot : L.bot i≤L.bot j) (hJ : L.J i∣L.J j) (hε : ε≤1/4)
    (hg₁ : 2*(L.J j:ℝ)/L.M (L.pairBase i j) ≤ ε) (hg₂ : L.pairGuard i j≤ε)
    (hs : L.RootSplit X i j) (hc : L.CyclicTest X i j n ε) :
    |(L.query i j n (L.J j) univ).value L - 1| ≤ 16*ε := by
  let q := L.query i j n (L.J j) univ
  rcases hc with ⟨pairs,hm,hcal⟩
  have h0 : q.base=L.bot i := min_eq_left hbot
  have hd : q.depth=j-L.bot i := by change max i j - min (L.bot i) (L.bot j) = _; simp [hij,hbot]
  have hc' := q.countCell_full_abs_le L hij hbot hJ h0 hd rfl rfl (fun _=>Iff.rfl) (fun _=>Iff.rfl)
      (fun _=>rfl) (fun u=>by apply Nat.mod_mod) pairs hm X ε (by rwa [RootSplit,L.active_inter_eq_Ico_common hij hbot] at hs) hcal
  exact q.value_error L (L.hJ j) hε hg₁ ((L.query_guard i j n _ _).trans_le hg₂) hc'

lemma badAt_of_cap {K : ℕ→ℕ} {R i j n : ℕ} (hi : L.J i ∣ L.J j) (hj : L.J j≤2*L.J i)
    (h : L.MaskCap K R i j) (s : ℕ) (hs : s∈L.active i ∩ L.active j) (cx cy : Fin 2) :
    (BadMass.badAt L i j n (L.J j) s cx cy).card ≤ 3*R := by
  let l := L.slot s
  let sx := Slot.shift l.p cx.val (l.x (L.dig s n))
  let sy := Slot.shift l.p cy.val (l.y (L.dig s n))
  obtain ⟨hk,_,he⟩ := h s hs
  have hh := l.irregular_tag_card_bound (n:=n) (sx:=sx) (sy:=sy) (L.hJ i) hi hj
      ((Nat.le_of_dvd (L.hJ j) hi).trans hk) hk (fun H hH=>he H hH _ (Nat.mod_lt _ (Nat.zero_lt_one.trans l.hp)) _ (Nat.mod_lt _ (Nat.zero_lt_one.trans l.hp)))
  apply Eq.trans_le _ hh
  congr 1
  ext z
  simp only [BadMass.badAt,mem_filter,BadMass.partner,TagCurvature.reflect_mod_eq,Nat.mod_mod,sx,sy,l]

lemma NearInputs.chartControl {L : Layout} {K : ℕ→ℕ} {X : ℕ→ℕ→ℝ} {R : ℕ→ℕ} (N : L.NearInputs K X R) : L.ChartControl := by
  constructor
  · filter_upwards [N.tags] with j hj i hi
    exact ⟨(hj i hi).2.1,(hj i hi).2.2.2⟩
  · intro ε hε
    let d := min (ε/16) (1/4)
    have hd : 0<d := lt_min (by positivity) (by norm_num)
    filter_upwards [N.tags,N.guards d hd,N.split,N.cyclic d hd] with j ht hg hs hc i hi n hn
    have h := L.value_of_split (mem_near_le hi) (ht i hi).1 (ht i hi).2.1 (min_le_right ..)
        (hg i hi).1 (hg i hi).2 (hs i hi) (hc i hi n hn)
    exact h.trans (by linarith [show d≤ε/16 from min_le_left ..])
  · filter_upwards [N.tags,N.guards (1/2) (by norm_num),N.cap,N.ratio] with j ht hg hc hr i hi n hn
    obtain ⟨hb,hJ,h2,hd⟩ := ht i hi
    have H := L.query_bad_bound (n:=n) (R:=R j) ((hg i hi).1.trans (by norm_num)) (hg i hi).2
      (fun s hs=>(hc i hi s hs).2.1) (L.badAt_of_cap hJ h2 (hc i hi))
    apply H.trans
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<1000)]
    apply le_trans _ hr
    have h0 : 0 ≤ (L.width j:ℝ)*(R j:ℝ)*2^(L.width j)/L.J j := by positivity
    linear_combination 119904000*h0
end E66.Layout
