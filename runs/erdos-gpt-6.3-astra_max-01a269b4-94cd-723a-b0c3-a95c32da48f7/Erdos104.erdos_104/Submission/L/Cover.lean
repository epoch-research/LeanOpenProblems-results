import Submission.L.Positive
import Submission.L.Tag

noncomputable section
namespace Erdos104.L
open Erdos104 D A M W T Z H P Filter Topology
variable {a : Frame} {τ : ℝ} {Y : Pulse a τ} {C : Pay} {F : ℕ → System} {z : Lens Y C F}
variable {ι : Type} [Fintype ι] {h : Lab Y ι}

theorem cover (hh : EquippedLab h C) {r : R} {x : Vec ι} (hx : h.Supp z r x) (b : ℝ)
    {δ : ℝ} (hd : 0 < δ) : Thick fun l : Line z => l.Active ∧ l.role = r ∧ |l.b - b| < δ ∧
      dist (h.val l) x < δ := by
  obtain ⟨j,hj⟩ := exists_ne r
  obtain ⟨_,_,hm⟩ := diverse z
  obtain ⟨l,hl,hr,_⟩ := ((hm j 1 one_pos).1).witness
  have hn : l.role ≠ r := by rwa [hr]
  have hs : l.m ≠ x h.m := by
    obtain ⟨H,ht⟩ := hx
    have hv : Seen z r (x h.m) := by
      refine ⟨H,fun ε hε => (ht ε hε).mono ?_⟩
      rintro t ⟨ha,hj,hb,hm⟩
      refine ⟨ha,hj,hb,?_⟩
      rw [← (normed hh ha).2,← Real.dist_eq]
      exact (dist_le_pi_dist (h.val t) x h.m).trans_lt hm
    exact sub_ne_zero.mp (Erdos104.H.AlignAux.sep_ne hv hn)
  let X := (b - l.b)/(l.m - x h.m)
  have ht : (l.m-x h.m)*X=b-l.b := mul_div_cancel₀ _ (sub_ne_zero.mpr hs)
  have hk := a.hk
  let ε := δ / (2*a.K + |X| + 1)
  have he : 0 < ε := div_pos hd (by linarith [abs_nonneg X])
  have heq : ε*(2*a.K + |X| + 1) = δ := div_mul_cancel₀ _ (by linarith [abs_nonneg X])
  obtain ⟨q,hq,hq'⟩ := bin (x := x) he
  obtain ⟨g,hg⟩ := hh.bins r q
  have hv := read_ask hh (bump_cont q) hg l
  obtain ⟨d,hpd,hp⟩ := positive hh hx (bump_cont q) (fun _ => le_max_left _ _) hq |l.b|
  have ha := flat hh.equip z l hl
  have hθ : 0 < l.θ X ε := by rw [ha.2 _ _ he]; exact mul_pos ha.1 (by positivity)
  apply ((hv X ε he).thick (mul_pos hθ (hpd.trans_le (hp l hl le_rfl hn _ hv)))).mono
  intro t ht'
  change 0 < Z.cone _ _ _ _ _ at ht'
  unfold Z.cone Lab.test at ht'
  split at ht'
  · exact False.elim (lt_irrefl _ ht')
  split at ht'
  case isFalse => simp at ht'
  next hh' =>
    have hm := hq' _ (right_ne_zero_of_mul ht'.ne')
    have ht₁ : |l.inter t-X| < ε := by
      have := left_ne_zero_of_mul ht'.ne'
      exact lt_of_not_ge (fun h => this (max_eq_left (sub_nonpos.mpr h)))
    have ht₂ : |t.m-x h.m| < ε := by
      rw [←(normed hh hh'.1).2,←Real.dist_eq]
      exact (dist_le_pi_dist _ _ _).trans_lt hm
    have hs' := Line.ne (show l.role ≠ t.role by rwa [hh'.2])
    have h1 : (l.m - t.m)*l.inter t = t.b - l.b := mul_div_cancel₀ _ (sub_ne_zero.mpr hs')
    have h2 : |l.m-t.m| ≤ 2*a.K := by linarith [abs_sub l.m t.m,l.mag,t.mag]
    refine ⟨hh'.1,hh'.2,?_,hm.trans_le ?_⟩
    · rw [show t.b - b = (l.m-t.m)*(l.inter t-X)-(t.m-x h.m)*X by linarith only [h1,ht]]
      refine lt_of_le_of_lt (abs_sub _ _) ?_
      rw [abs_mul,abs_mul]
      linarith only [heq,he,mul_le_mul h2 ht₁.le (abs_nonneg _) (by linarith : 0 ≤ 2*a.K),
        mul_le_mul_of_nonneg_right ht₂.le (abs_nonneg X)]
    · linarith only [heq,he,mul_nonneg he.le (abs_nonneg X),mul_le_mul_of_nonneg_left hk he.le]

theorem compact (hh : EquippedLab h C) (z : Lens Y C F) (r : R) :
    IsCompact {x : Vec ι | h.Supp z r x} := by
  have closed : IsClosed {x : Vec ι | h.Supp z r x} := by
    apply isClosed_of_closure_subset
    intro x hx
    refine ⟨1,fun δ hd => ?_⟩
    obtain ⟨y,hy,hs⟩ := Metric.mem_closure_iff.mp hx (δ/2) (half_pos hd)
    apply (cover hh hy 0 (lt_min one_pos (half_pos hd))).mono
    rintro l ⟨hl,h1,h2,h3⟩
    rw [sub_zero] at h2
    exact ⟨hl,h1,(lt_min_iff.mp h2).1.le,by linarith [dist_triangle_right (h.val l) x y,(lt_min_iff.mp h3).2]⟩
  obtain ⟨B,hb,hV⟩ := h.region (z := z) hh
  refine (isCompact_closedBall (0:Vec ι) (B+1)).of_isClosed_subset closed ?_
  rintro x ⟨_,ht⟩
  obtain ⟨l,_,_,_,h1⟩ := (ht 1 one_pos).witness
  rw [Metric.mem_closedBall,dist_zero_right]
  linarith [hV l,abs_le.mp (abs_norm_sub_norm_le (h.val l) x),dist_eq_norm (h.val l) x]
end Erdos104.L
