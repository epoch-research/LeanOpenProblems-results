import Submission.Core
import Submission.SamplingTests
import Submission.SamplingCaps
import Submission.SamplingDiameter

/-! # Sampling one robust block

In `Reservoir`, all sets (marks, returns, faults, and certificate shores) use
the physical vertex type. Only the path uses an induced vertex type, to make
its avoidance guarantees intrinsic. -/

open Finset SimpleGraph
open scoped Classical
namespace EGSolve.Sampling
open Hierarchy (degreeTo Robust Shores)
variable {V : Type*} [Fintype V]

/-- The surviving graph, with arbitrary simultaneous physical faults. -/
abbrev faulted (G F : SimpleGraph V) (R Z : Finset V) :=
  (G \ F).induce ((R \ Z : Finset V) : Set V)

/-- Conclusions for one block. The sample keeps at least half the marks
*outside*, without any lower bound on their number. -/
structure Reservoir (G : SimpleGraph V) (B M R : Finset V) (q d K D : ℕ) : Prop where
  sub : R ⊆ B
  marks : M.card ≤ 2*(M \ R).card
  degree : ∀ v ∈ B, d ≤ 6*degreeTo G R v
  robust : Robust G R (K/1000) (D/100)
  spokes : ∀ (Z : Finset V) (F : SimpleGraph V), Z.card ≤ K/1000 → F.maxDegree ≤ D/100 →
    ∀ v ∈ B, ∃ w ∈ R \ Z, (G \ F).Adj v w
  paths : ∀ (Z : Finset V) (F : SimpleGraph V), Z.card ≤ K/1000 → F.maxDegree ≤ D/100 →
    ∀ x y : ↥(R \ Z), ∃ p : (faulted G F R Z).Walk x y, p.IsPath ∧ p.length ≤ 24*q

omit [Fintype V] in
private lemma nbhd_inter {G : SimpleGraph V} {B R : Finset V} (hr : R ⊆ B) (x : V) :
    nbhd G B x ∩ R = nbhd G R x := by
  ext w; simp only [mem_inter,mem_nbhd]; specialize @hr w; tauto

omit [Fintype V] in
private lemma shore_large {G : SimpleGraph V} {X Y R Z : Finset V} {d K D : ℕ}
    (hx : X.Nonempty) (hdeg : ∀ x ∈ X, d ≤ 6*degreeTo G R x)
    (hbad : ∀ x ∈ X, degreeTo G Y x ≤ D/100) (hparts : ∀ w ∈ R, w ∈ X ∨ w ∈ Y ∨ w ∈ Z)
    (hz : Z.card ≤ K/1000) (hk : 16*K ≤ d) (hK : 0 < K) (hD : D ≤ K) : K < X.card := by
  classical
  obtain ⟨x,hx⟩ := hx
  have hsub : nbhd G R x ⊆ (X ∪ Z) ∪ nbhd G Y x := by
    intro w hw
    obtain ⟨hr,he⟩ := mem_nbhd.mp hw
    rcases hparts w hr with h | h | h
    · exact mem_union_left _ (mem_union_left _ h)
    · exact mem_union_right _ (mem_nbhd.mpr ⟨h,he⟩)
    · exact mem_union_left _ (mem_union_right _ h)
  have := (card_le_card hsub).trans (card_union_le ..)
  have := card_union_le X Z
  have h₁ : d ≤ 6*(nbhd G R x).card := hdeg x hx
  have h₂ : (nbhd G Y x).card ≤ D/100 := hbad x hx
  omega

omit [Fintype V] in
private theorem robust_of_tests {G : SimpleGraph V} {B R : Finset V} {q d K D : ℕ}
    (hR : R ⊆ B) (hd : 0 < d) (hq : 0 < q) (hsize : B.card ≤ q*d)
    (hdeg : ∀ x ∈ B, d ≤ 2*degreeTo G B x) (hscale : 16*q*K ≤ d)
    (hD : 0 < D) (hDK : D ≤ K) (hrdeg : ∀ x ∈ B, d ≤ 6*degreeTo G R x)
    (hpair : ∀ x ∈ B, ∀ y ∈ B, Passes K R (nbhd G B x ∩ nbhd G B y))
    (hstar : ∀ A ⊆ B, A.card ≤ 4*q → K < (shore G B K A).card → K < (B \ shore G B K A).card →
      ∀ Z : Finset V, Z.card ≤ K/1000 → ∃ v ∈ R \ Z, D/100 < degreeTo (boundary G B (shore G B K A)) (R \ Z) v) :
    Robust G R (K/1000) (D/100) := by
  classical
  intro X Y hs
  by_contra! hbad
  obtain ⟨hx,hy⟩ := hbad
  let Z := R \ (X ∪ Y)
  have hz : Z.card ≤ K/1000 := hs.deleted
  have hxr : X ⊆ R := subset_union_left.trans hs.sub
  have hyr : Y ⊆ R := subset_union_right.trans hs.sub
  have hparts (w) (hw : w ∈ R) : w ∈ X ∨ w ∈ Y ∨ w ∈ Z := by
    simp only [Z,mem_sdiff,mem_union]; tauto
  have hk : 16*K ≤ d := (show 16*K ≤ 16*q*K by gcongr; omega).trans hscale
  have hX := shore_large hs.left_nonempty (fun x h => hrdeg x (hR (hxr h))) hx hparts hz hk (hD.trans_le hDK) hDK
  have hY := shore_large hs.right_nonempty (fun x h => hrdeg x (hR (hyr h))) hy
    (fun w hw => by have := hparts w hw; tauto) hz hk (hD.trans_le hDK) hDK
  let N := nbhd G B
  have hap {x y} (hxx : x ∈ X) (hyy : y ∈ Y) : (N x ∩ N y).card ≤ K := by
    by_contra! hgt
    have hl := hpair x (hR (hxr hxx)) y (hR (hyr hyy)) hgt.le
    have hsub : (N x ∩ N y) ∩ R ⊆ (nbhd G Y x ∪ nbhd G X y) ∪ Z := by
      intro w hw
      obtain ⟨hn,hr⟩ := mem_inter.mp hw
      obtain ⟨hxw,hyw⟩ := mem_inter.mp hn
      rcases hparts w hr with h | h | h
      · exact mem_union_left _ (mem_union_right _ (mem_nbhd.mpr ⟨h,(mem_nbhd.mp hyw).2⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_nbhd.mpr ⟨h,(mem_nbhd.mp hxw).2⟩))
      · exact mem_union_right _ h
    have h₁ := (card_le_card hsub).trans (card_union_le ..)
    have h₂ := card_union_le (nbhd G Y x) (nbhd G X y)
    have h₃ : (nbhd G Y x).card ≤ D/100 := hx x hxx
    have h₄ : (nbhd G X y).card ≤ D/100 := hy y hyy
    change (N x ∩ N y).card ≤ 3*((N x ∩ N y) ∩ R).card at hl
    omega
  obtain ⟨A,hAX,hA,hXS⟩ := anchors (hxr.trans hR) hd hq hsize (fun x h => hdeg x (hR (hxr h))) hscale
  let S := shore G B K A
  have hYS : Y ⊆ B \ S := by
    intro y hy
    refine mem_sdiff.mpr ⟨hR (hyr hy),fun h => ?_⟩
    obtain ⟨_,a,ha,hh⟩ := mem_filter.mp h
    exact hh.not_ge (by rw [inter_comm]; exact hap (hAX ha) hy)
  obtain ⟨v,hv,hvdeg⟩ := hstar A (hAX.trans (hxr.trans hR)) hA (hX.trans_le (card_le_card hXS))
    (hY.trans_le (card_le_card hYS)) Z hz
  have side {w} (hw : w ∈ R \ Z) : w ∈ X ∨ w ∈ Y := by
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hw; have := hparts w hr; tauto
  rcases side hv with hvx | hvy
  · apply hvdeg.not_ge
    refine (card_le_card (show nbhd (boundary G B S) (R \ Z) v ⊆ nbhd G Y v from ?_)).trans (hx v hvx)
    intro w hw
    obtain ⟨hw,he,_,_,hc⟩ := mem_nbhd.mp hw
    refine mem_nbhd.mpr ⟨?_,he⟩
    rcases side hw with hx | hy
    · have := hXS hx; have := hXS hvx; tauto
    · exact hy
  · apply hvdeg.not_ge
    refine (card_le_card (show nbhd (boundary G B S) (R \ Z) v ⊆ nbhd G X v from ?_)).trans (hy v hvy)
    intro w hw
    obtain ⟨hw,he,_,_,hc⟩ := mem_nbhd.mp hw
    refine mem_nbhd.mpr ⟨?_,he⟩
    rcases side hw with hx | hy
    · exact hx
    · have := (mem_sdiff.mp (hYS hy)).2; have := (mem_sdiff.mp (hYS hvy)).2; tauto

/-- A deterministic certificate list for the block. Passing every one of
its large tests suffices for all fault scenarios, with no union bound over
those scenarios. `M` below is needed only for the separate marking field. -/
theorem block_test_certificate (G : SimpleGraph V) (B : Finset V) (q d K D : ℕ)
    (hq : 0 < q) (hsize : B.card ≤ q*d) (horder : B.card ≤ 2^q)
    (hscale : 16*q*K ≤ d) (hDK : D ≤ K) (hD : 0 < D)
    (hdeg : ∀ x ∈ B, d ≤ 2*degreeTo G B x) (hrob : Robust G B K D) :
    ∃ F : Finset (Finset V), (∀ S ∈ F, S ⊆ B) ∧ 2*F.card < 2^(testBits q) ∧
      ∀ R ⊆ B, (∀ S ∈ F, Passes D R S) → ∀ M : Finset V, M.card ≤ 2*(M \ R).card →
        Reservoir G B M R q d K D := by
  classical
  let S := shore G B K
  let H := fun A => boundary G B (S A)
  choose J hJ using fun A => exists_cap (H A) B D
  let N := nbhd G B
  obtain ⟨F,hF,hsizeF,hn,hp,hcut⟩ := test_family B q horder N (fun A => sat (J A) B D)
    (fun A => nbhd (J A) B) (fun x _ => nbhd_sub ..) (fun _ => filter_subset ..) (fun _ _ _ => nbhd_sub ..)
  refine ⟨F,hF,hsizeF,?_⟩
  intro R hr hpass M hM'
  have hk : 16*K ≤ d := (show 16*K ≤ 16*q*K by gcongr; omega).trans hscale
  have hd : 0 < d := by omega
  have hret (v) (hv : v ∈ B) : d ≤ 6*degreeTo G R v := by
    have h := hdeg v hv
    change d ≤ 2*(N v).card at h
    have hh := hpass _ (hn v hv) (by omega)
    change (N v).card ≤ 3*(nbhd G B v ∩ R).card at hh
    rw [nbhd_inter hr] at hh
    change d ≤ 6*(nbhd G R v).card
    omega
  have hrs : Robust G R (K/1000) (D/100) := by
    apply robust_of_tests hr hd hq hsize hdeg hscale hD hDK hret
    · intro x hx y hy hhigh
      exact hpass _ (hp x hx y hy) (hDK.trans hhigh)
    · intro A hA hAc hleft hright Z hz
      have hc := hcut A hA hAc
      have hs := many_sat (S := S A) (filter_subset ..) (hJ A) hrob hleft hright
      have hsat := hpass _ hc.1 (hDK.trans hs.le)
      obtain ⟨v,hv,hh⟩ := surviving_center (hJ A) hr hD hz (hs.trans_le hsat) (by
        intro v hv
        obtain ⟨hvb,he⟩ := mem_filter.mp hv
        have h := hpass _ (hc.2 v hvb) he.ge
        rwa [he] at h)
      refine ⟨v,hv,hh.trans_le (card_le_card (show nbhd (J A) (R \ Z) v ⊆ nbhd (H A) (R \ Z) v from ?_))⟩
      intro w hw; obtain ⟨hw,he⟩ := mem_nbhd.mp hw
      exact mem_nbhd.mpr ⟨hw,(hJ A).sub he⟩
  refine ⟨hr,hM',hret,hrs,?_,?_⟩
  · intro Z F hz hf v hv
    by_contra! hno
    have hs : nbhd G R v ⊆ Z ∪ F.neighborFinset v := by
      intro w hw
      obtain ⟨hwr,he⟩ := mem_nbhd.mp hw
      by_cases hwz : w ∈ Z
      · exact mem_union_left _ hwz
      · refine mem_union_right _ ((F.mem_neighborFinset _ _).mpr (by
          by_contra h; exact hno w (mem_sdiff.mpr ⟨hwr,hwz⟩) ⟨he,h⟩))
    have hh := (card_le_card hs).trans (card_union_le ..)
    rw [F.card_neighborFinset_eq_degree] at hh
    have := (F.degree_le_maxDegree v).trans hf
    have hrv : d ≤ 6*(nbhd G R v).card := hret v hv
    omega
  · intro Z F hz hf x y
    exact short_paths_of_robust hrs hz hf hd ((card_le_card hr).trans hsize) (fun x hx => hret x (hr hx))
      (by omega) x y

/-- Finite quantitative one-block theorem. `d` is the original degree scale:
the block itself need only retain half of it. The logarithmic counting cost
`16*testBits q` is only quadratic in `q`. -/
theorem sample_block (G : SimpleGraph V) (B M : Finset V) (q d K D : ℕ)
    (hM : M ⊆ B) (hq : 0 < q) (hsize : B.card ≤ q*d) (horder : B.card ≤ 2^q)
    (hscale : 16*q*K ≤ d) (hDK : D ≤ K) (hbits : 16*testBits q ≤ D)
    (hdeg : ∀ x ∈ B, d ≤ 2*degreeTo G B x) (hrob : Robust G B K D) :
    ∃ R, Reservoir G B M R q d K D := by
  classical
  have hD : 0 < D := (by unfold testBits; omega : 0 < 16*testBits q).trans_le hbits
  obtain ⟨F,hsub,hcount,hcert⟩ := block_test_certificate G B q d K D hq hsize horder hscale hDK hD hdeg hrob
  obtain ⟨R,hr,hm,hpass⟩ := balanced_marks hM F (testBits q) hsub hcount
  exact ⟨R,hcert R hr (fun S hs hlarge => hpass S hs (hbits.trans hlarge)) M hm⟩

end EGSolve.Sampling
