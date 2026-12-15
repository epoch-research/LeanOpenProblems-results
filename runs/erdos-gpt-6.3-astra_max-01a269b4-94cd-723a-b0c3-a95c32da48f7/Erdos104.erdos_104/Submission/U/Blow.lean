import Submission.U.Motion
import Submission.U.Budget
import Submission.U.Interp
noncomputable section
namespace Erdos104.U
open Erdos104 D A M W T Z H P L B G I J Filter Topology
open scoped Classical
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι} {l : Line z} {p : Dots}
variable {s : Seed h z} {x : Source h z} {α δ k' : ℝ}

namespace Best

abbrev speed (b : Best s x α) (i : ℕ) (v : V) (e : Edge) :=
  residual s x.p (b.A i) i v e / b.σ i

abbrev ratio (b : Best s x α) (i : ℕ) := x.ρ i / b.σ i

abbrev bends (b : Best s x α) (u : Line z → Code) := ∀ l : Line z, central l → ∀ t : Touch l,
  Tendsto (fun i => b.speed i (l.seq i) (t.e i)) z.U (𝓝 (ev (u l) t.X))

lemma rel (ht : 0 < τ) (hs : Sane h z) (b : Best s x α) :
    ∀ᶠ i in z.U, ∀ e ∈ coreE z i,
      let m := fun j => (s.val i (v e j)).1 h.m
      L.rel m (fun j => b.speed i (v e j) e) = 0 ∧
      (∀ j, |m j| ≤ a.K) ∧ (∀ j j', j ≠ j' → 1 ≤ a.K * |m j-m j'|) := by
  filter_upwards [s.lift,b.nice] with i hi hb e he
  obtain ⟨hc,p,hp⟩ := hi e he
  change (fun j => (s.val i (v e j)).1) ∈ loci h at hc
  have hu (j) := hs.thick _ hc j
  have ha := J.affine_rel (pencils ht hs) hb.1 hc p (x.p i e)
  refine ⟨?_,fun j => (Lab.pole hs.eq (hu j)).2,fun j j' => Lab.gap hs.eq (hu j) (hu j')⟩
  change ∀ j, (s.val i (v e j)).2 = p.2 - (s.val i (v e j)).1 h.m * p.1 at hp
  simp only [L.rel,speed,residual,hp,← mul_div_assoc,← add_div]
  apply (div_eq_zero_iff).mpr; left
  unfold L.rel at ha
  linear_combination -ha

private lemma boundOne {K A B C X Y Z : ℝ} (hk : 0 ≤ K) (ha : 1 ≤ K * |A|)
    (hb : |B| ≤ 2*K) (hc : |C| ≤ 2*K) (hr : A*X + B*Y + C*Z = 0)
    (hy : |Y| ≤ 1) (hz : |Z| ≤ 1) : |X| ≤ 4*K^2 := by
  have he : A*X = -(B*Y + C*Z) := by linarith only [hr]
  calc
    |X| ≤ K * |A| * |X| := le_mul_of_one_le_left (abs_nonneg _) ha
    _ = K * |B*Y + C*Z| := by rw [mul_assoc, ← abs_mul, he, abs_neg]
    _ ≤ K * (2*K*1 + 2*K*1) := by
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hk
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hb hy (abs_nonneg _) (by positivity))
        (mul_le_mul hc hz (abs_nonneg _) (by positivity))
    _ = _ := by ring

private lemma boundAll {m w : R → ℝ} (hr : L.rel m w = 0)
    (hm : ∀ j, |m j| ≤ a.K) (hsep : ∀ i j, i ≠ j → 1 ≤ a.K * |m i-m j|)
    (q : R) (hs : ∀ j, j ≠ q → |w j| ≤ 1) : |w q| ≤ 4*a.K^2 := by
  have hk : 0 ≤ a.K := zero_le_one.trans a.hk
  have hmag (i j : R) : |m i - m j| ≤ 2*a.K := (abs_sub _ _).trans (by linarith [hm i,hm j])
  unfold L.rel at hr
  fin_cases q
  · exact boundOne hk (hsep 1 2 (by decide)) (hmag 2 0) (hmag 0 1) hr (hs 1 (by decide)) (hs 2 (by decide))
  · refine boundOne hk (hsep 2 0 (by decide)) (hmag 0 1) (hmag 1 2) ?_ (hs 2 (by decide)) (hs 0 (by decide))
    rw [add_comm, ← add_assoc]; exact hr
  · refine boundOne hk (hsep 0 1 (by decide)) (hmag 1 2) (hmag 2 0) ?_ (hs 0 (by decide)) (hs 1 (by decide))
    rw [add_assoc, add_comm]; exact hr

lemma samples (ht : 0 < τ) (hs : Sane h z) (b : Best s x α) (hr : Abundant z α δ) (hl : central l) :
    ∃ t : Node → Touch l, Function.Injective (fun j => (t j).X) ∧
    (∀ j, |(t j).X| ≤ width a) ∧ (∀ i j, i ≠ j → δ ≤ |(t i).X - (t j).X|) ∧
    ∀ j, ∀ᶠ i in z.U, |b.speed i (l.seq i) ((t j).e i)| ≤ 4*a.K^2 := by
  let E := fun i => (center z i).filter fun v => ¬ok s x.p (b.A i) i v (b.σ i)
  obtain ⟨t,hg⟩ := hr.2.2 E (b.nice.mono fun _ hi => hi.2.2.2) l hl
  refine ⟨fun i => touch (hg.1 i),hg.inj hr.2.1,?_,hg.2.1,?_⟩
  · intro j
    change |(t j).pt.1| ≤ _
    rw [← Real.norm_eq_abs]; exact (norm_fst_le _).trans (hg.2.2.1 j).le
  intro j
  have hq (k : R) : ∀ᶠ i in z.U, v ((t j).e i) k ∈ center z i ∧
      (k ≠ l.role → v ((t j).e i) k ∉ E i) := by
    by_cases he : k = l.role
    · subst k; filter_upwards [hl,hg.1 j] with i hi hi'; rw [hi'];simp [hi]
    obtain ⟨hc,hm⟩ := hg.2.2.2 j k he
    filter_upwards [hc,hm,(t j).matchV] with i hi hi' hmatch
    rw [hmatch]; exact ⟨hi,fun _ => hi'⟩
  filter_upwards [(t j).mem,b.rel ht hs,eventually_all.mpr hq,hg.1 j,
    (t j).loc.tend.norm.eventually_lt_const (hg.2.2.1 j)] with i hi hb hi' he hw
  obtain ⟨hr,hm,hs⟩ := hb _ (Finset.mem_filter.mpr ⟨hi,fun k => (hi' k).1⟩)
  rw [← he]
  refine boundAll hr hm hs _ fun k hk => ?_
  have ho := of_not_not fun hn => (hi' k).2 hk (Finset.mem_filter.mpr ⟨(hi' k).1,hn⟩)
  rw [speed,abs_div,abs_of_pos (b.pos i),div_le_iff₀ (b.pos i),one_mul]
  exact ho _ (Finset.mem_filter.mpr ⟨hi,hw.le⟩) rfl

theorem tend_zero (ht : 0 < τ) (hs : Sane h z) (b : Best s x α) (hr : Abundant z α δ) :
    Tendsto b.A z.U (𝓝 0) := by
  have hb : Bd z.time b.A := ⟨1,b.nice.mono fun _ hi => hi.2.1⟩
  have h0 : limU z.time b.A = 0 := by
    apply affine_ext ht hs (free_limit (b.nice.mono fun _ hi => hi.1) hb.tend)
    intro l hl
    obtain ⟨t,hi,_,_,htb⟩ := b.samples ht hs hr hl
    have ha : Poly (fun X => affine h.m (limU z.time b.A) (h.val l) l.b (l.point X)) := by
      simpa only [(L.normed hs.eq hl.active).2] using poly_affine h.m (limU z.time b.A) (h.val l) l.b
    suffices (fun X => affine h.m (limU z.time b.A) (h.val l) l.b (l.point X)) = fun _ => 0 from
      fun X => congrFun this X
    refine code_ext ha (by simpa using poly_line 0 0) hi fun j => ?_
    have hspeed : Bd z.time (fun i => b.speed i (l.seq i) ((t j).e i)) :=
      ⟨_,by simpa only [Real.norm_eq_abs] using htb j⟩
    have hlim := hspeed.tend.mul b.tiny
    simp only [speed,div_mul_cancel₀ _ (b.pos _).ne',mul_zero] at hlim
    exact neg_eq_zero.mp (tendsto_nhds_unique (residual_tend s x.correct hb.tend hl (t j)) hlim)
  exact h0 ▸ hb.tend

end Best
end Erdos104.U
