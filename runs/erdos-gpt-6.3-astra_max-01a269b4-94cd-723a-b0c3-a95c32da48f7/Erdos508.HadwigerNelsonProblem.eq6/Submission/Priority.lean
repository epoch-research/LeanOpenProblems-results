import Submission.Near

namespace Near508

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- On a compact shell, keep a uniform positive reserve `r` in the distance
estimate, in addition to twice the error of the chosen representative. -/
private theorem shell_reserve (S : Fin 6 → Set E) (closed : ∀ i, IsClosed (S i))
    {K T : Set E} (kc : IsCompact K) (tc : IsCompact T) (tk : T ⊆ K)
    (bad : ∀ x ∈ T, ∃ i, x ∈ S i ∧ ∀ y ∈ K ∩ S i, dist x y ≠ 1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ T, ∃ i, ∃ a ∈ K ∩ S i, dist x a < ε ∧
      ∀ b ∈ K ∩ S i, 2 * dist x a + 2*r ≤ |dist a b - 1| := by
  classical
  have local_gap (a : T) : ∃ i, a.val ∈ S i ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ε ∧
      ∀ b ∈ K ∩ S i, 4*ρ ≤ |dist a.val b - 1| := by
    obtain ⟨i, ha, hi⟩ := bad a a.property
    have hcont : Continuous (fun b : E => |dist a.val b - 1|) := by fun_prop
    obtain ⟨b, hb, hm⟩ := (kc.inter_right (closed i)).exists_isMinOn
      ⟨a.val, tk a.property, ha⟩ hcont.continuousOn
    have hp : 0 < |dist a.val b - 1| := abs_pos.mpr (sub_ne_zero.mpr (hi b hb))
    refine ⟨i, ha, min ε (|dist a.val b - 1| / 4), by positivity, min_le_left _ _, ?_⟩
    intro y hy
    have h : |dist a.val b - 1| ≤ |dist a.val y - 1| := hm hy
    linarith only [h, min_le_right ε (|dist a.val b - 1| / 4)]
  choose c hc ρ hp he' gap using local_gap
  obtain ⟨s, hs⟩ := tc.elim_finite_subcover (fun a : T => Metric.ball a.val (ρ a))
    (fun _ => Metric.isOpen_ball) (fun x hx => Set.mem_iUnion.mpr
      ⟨⟨x, hx⟩, Metric.mem_ball_self (hp ⟨x, hx⟩)⟩)
  have lower : ∃ r : ℝ, 0 < r ∧ ∀ a ∈ s, r ≤ ρ a := by
    by_cases ne : s.Nonempty
    · obtain ⟨a, _, ha⟩ := s.exists_min_image ρ ne
      exact ⟨ρ a, hp a, ha⟩
    · exact ⟨1, one_pos, fun a ha => (ne ⟨a, ha⟩).elim⟩
  obtain ⟨r, hr, lr⟩ := lower
  refine ⟨r, hr, ?_⟩
  intro x hx
  obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (hs hx)
  have d : dist x a.val < ρ a := Metric.mem_ball.mp hxa
  refine ⟨c a, a.val, ⟨tk a.property, hc a⟩, d.trans_le (he' a), ?_⟩
  intro b hb
  linarith only [d, lr a ha, gap a b hb]

private def DiskApprox (S : Fin 6 → Set E) (K : Set E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g : E → Fin 6, ∃ δ : ℝ, 0 < δ ∧
    (∀ x ∈ K, ∃ a ∈ K ∩ S (g x), dist x a < ε) ∧
    ∀ x ∈ K, ∀ y ∈ K, g x = g y → δ ≤ |dist x y - 1|

private theorem extend_disk (S : Fin 6 → Set E) (closed : ∀ i, IsClosed (S i))
    {L K T : Set E} (kc : IsCompact K) (tc : IsCompact T) (tk : T ⊆ K)
    (lk : L ⊆ K) (cover : K ⊆ L ∪ T)
    (bad : ∀ x ∈ T, ∃ i, x ∈ S i ∧ ∀ y ∈ K ∩ S i, dist x y ≠ 1)
    (old : DiskApprox S L) : DiskApprox S K := by
  classical
  intro ε he
  obtain ⟨r, hr, shell⟩ := shell_reserve S closed kc tc tk bad he
  obtain ⟨g, δ, hd, approx, sep⟩ := old (min ε r) (lt_min he hr)
  have assign : ∀ x ∈ K, ∃ i, ∃ a ∈ K ∩ S i, dist x a < ε ∧
      ((x ∈ L ∧ i = g x ∧ dist x a < r) ∨
       ∀ b ∈ K ∩ S i, 2 * dist x a + 2*r ≤ |dist a b - 1|) := by
    intro x hx
    rcases cover hx with hl | ht
    · obtain ⟨a, ha, h⟩ := approx x hl
      exact ⟨g x, a, ⟨lk ha.1, ha.2⟩, (lt_min_iff.mp h).1,
        Or.inl ⟨hl, rfl, (lt_min_iff.mp h).2⟩⟩
    · obtain ⟨i, a, ha, h, gap⟩ := shell x ht
      exact ⟨i, a, ha, h, Or.inr gap⟩
  choose! c hc using assign
  refine ⟨c, min δ r, lt_min hd hr, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, ha, h, _⟩ := hc x hx
    exact ⟨a, ha, h⟩
  intro x hx y hy eq
  obtain ⟨a, ha, _, ax⟩ := hc x hx
  obtain ⟨b, hb, _, by'⟩ := hc y hy
  have upper : |dist a b - 1| ≤ dist x a + dist y b + |dist x y - 1| := by
    refine (abs_sub_le _ (dist x y) _).trans (add_le_add_left ?_ _)
    rw [abs_sub_le_iff]
    have h := dist_triangle4_right a b x y
    rw [dist_comm a x, dist_comm b y] at h
    constructor <;> linarith only [h, dist_triangle4_right x y a b]
  have mr := min_le_right δ r
  rcases ax with ⟨xl, xc, dx⟩ | gx <;> rcases by' with ⟨yl, yc, dy⟩ | gy
  · exact (min_le_left _ _).trans (sep x xl y yl (xc.symm.trans (eq.trans yc)))
  · have h := gy a (eq ▸ ha)
    rw [dist_comm b a] at h
    linarith only [upper, mr, h, dx, dist_nonneg (x := y) (y := b)]
  · linarith only [upper, mr, gx b (eq.symm ▸ hb), dy, dist_nonneg (x := x) (y := a)]
  · have h := gy a (eq ▸ ha)
    rw [dist_comm b a] at h
    linarith only [upper, mr, hr, h, gx b (eq.symm ▸ hb)]

theorem priority (f : E → Fin 6) : ∃ x : E, ‖x‖ ≤ 21 ∧ ∀ i : Fin 6,
    x ∈ closure {z | f z = i} → ∃ y ∈ closure {z | f z = i},
      dist x y = 1 ∧ ‖y‖^2 ≤ ‖x‖^2 + (1/2 : ℝ) := by
  classical
  by_contra h
  push Not at h
  let S (i : Fin 6) := closure {z | f z = i}
  let K (n : ℕ) : Set E := {x | ‖x‖ ≤ 21 ∧ ‖x‖^2 ≤ (n : ℝ)/2}
  have compact (n : ℕ) : IsCompact (K n) := by
    have hb : IsCompact {x : E | ‖x‖ ≤ 21} := by
      simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : E) 21
    exact hb.inter_right (isClosed_le (continuous_norm.pow 2) continuous_const)
  have disks (n : ℕ) : DiskApprox S (K n) := by
    induction n with
    | zero =>
      have zero (x : E) (hx : x ∈ K 0) : x = 0 := by
        have h0 : ‖x‖^2 ≤ ((0 : ℕ) : ℝ)/2 := hx.2
        simpa using h0
      intro ε he
      refine ⟨f, 1, one_pos, ?_, ?_⟩
      · intro x hx
        exact ⟨x, ⟨hx, subset_closure (show f x = f x from rfl)⟩, by simpa using he⟩
      · intro x hx y hy _
        simp [zero x hx, zero y hy]
    | succ n ih =>
      let T := K (n+1) ∩ {x : E | (n : ℝ)/2 ≤ ‖x‖^2}
      have tc : IsCompact T := (compact (n+1)).inter_right
        (isClosed_le continuous_const (continuous_norm.pow 2))
      refine extend_disk S (fun _ => isClosed_closure) (compact (n+1)) tc
        Set.inter_subset_left ?_ ?_ ?_ ih
      · intro x hx
        refine ⟨hx.1, hx.2.trans ?_⟩
        push_cast
        linarith
      · intro x hx
        rcases le_total (‖x‖^2) ((n : ℝ)/2) with hl | ht
        · exact Or.inl ⟨hx.1, hl⟩
        · exact Or.inr ⟨hx, ht⟩
      · intro x hx
        obtain ⟨i, hi, bad⟩ := h x hx.1.1
        refine ⟨i, hi, ?_⟩
        intro y hy d
        have hu : ‖y‖^2 ≤ ((n+1 : ℕ) : ℝ)/2 := hy.1.2
        push_cast at hu
        have hl : (n : ℝ)/2 ≤ ‖x‖^2 := hx.2
        linarith [bad y hy.2 d]
  obtain ⟨g, δ, hd, _, sep⟩ := disks 882 1 one_pos
  let l := 1 - min δ (1/2)
  have hl : 0 < l := by unfold l; linarith [min_le_right δ (1/2)]
  have hu : l < 1 := by unfold l; have := lt_min hd (show (0 : ℝ) < 1/2 by norm_num); linarith
  obtain ⟨x, y, eq, lo, hi, bx, by'⟩ := dense_mono g hl hu
  have mem (z : E) (hz : ‖z‖ ≤ 10*(l+1)) : z ∈ K 882 := by
    refine ⟨by linarith, ?_⟩
    norm_num
    nlinarith [norm_nonneg z, show ‖z‖ ≤ 21 by linarith]
  have hs := sep x (mem x bx) y (mem y by') eq
  rw [abs_of_neg (sub_neg.mpr hi)] at hs
  unfold l at lo
  linarith [min_le_left δ (1/2)]

end Near508
