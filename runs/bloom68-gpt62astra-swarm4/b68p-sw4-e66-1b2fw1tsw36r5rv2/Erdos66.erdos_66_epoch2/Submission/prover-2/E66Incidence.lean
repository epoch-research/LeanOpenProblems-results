import Submission.E66IncidenceCount

/-! Ordered epoch endpoint. The address test and the ordinary candidates do not depend on
the choice of counting grid. Only the numerical wrapper and native field data do. -/
noncomputable section
namespace E66Incidence
open E66Layout E66Calendar E66PhysicalGraph E66PhysicalGraph.Comparison
open scoped Classical

/-- On the input grid of a neighbouring round the singleton-twin alternative is
impossible: every actual new scalar has width at least the reference width. -/
theorem input_scalar (C : Shape) (m u : ℕ) {L : Layout} (D : Overlay L (C.snapshot m u) (C.w m))
    (o : D.routes.Orbit) : D.Scalar o := by
  rcases D.loop_cases o with H | ⟨x,h,_,eq,_,hn⟩
  · exact H
  · have he := C.snapshot_width (hn 0 (by decide))
    change h = C.w m ∨ h = C.w (m+1) at he
    have := C.w_pos m; have hm : C.w m ≤ C.w (m+1) := C.w_monotone (Nat.le_succ m); omega

/-- Strong seam classification at the specified shared width, not an existential choice
of unrelated grids. A singleton input of a singleton round can instead be wholly below. -/
theorem seam_grid (C : Shape) (m u v : ℕ) :
    (∃ D : Overlay (C.snapshot m u) (C.snapshot (m+1) v) (C.w (m+1)), ∀ o, D.Scalar o) ∨
      2*(C.snapshot m u).half ≤ (C.snapshot (m+1) v).half := by
  suffices S : Nonempty (Overlay (C.snapshot m u) (C.snapshot (m+1) v) (C.w (m+1))) ∨
      2*(C.snapshot m u).half ≤ (C.snapshot (m+1) v).half by
    rcases S with H | sep
    · obtain ⟨D⟩ := H; exact .inl ⟨D,input_scalar C _ _ D⟩
    · exact .inr sep
  obtain ⟨H⟩ := incoming (C.mode (m+1)) (C.w (m+1)) v
  change Incoming (C.snapshot (m+1) v) _ _ at H
  rw [(C.mode_axes _).1, ← (C.mode_axes m).2.1,← (C.mode_axes m).2.2] at H
  rw [← (C.mode_axes m).2.2]; unfold Shape.snapshot; cases hm : C.mode m with
  | merge d =>
    rw [hm] at H; obtain ⟨_,⟨F⟩⟩ := merge_output_form (d := d) (u := u) (w := C.w m)
    exact .inl ⟨adjacent (by have := C.w_pos m; omega : 0 < 2*C.w m) F H⟩
  | grow d =>
    rw [hm] at H; obtain ⟨_,⟨F⟩⟩ := grow_output_form (d := d) (u := u) (w := C.w m)
    exact .inl ⟨adjacent (C.w_pos m) F H⟩
  | single =>
    rw [hm] at H; by_cases hu : u<Mode.single.promotions
    · change u<1 at hu; rw [show u=0 by omega,Mode.snapshot_zero]; right
      change 2*(1*C.w m) ≤ (C.snapshot (m+1) v).half; rw [H.half]; have := H.atLeast
      change 1 ≤ H.b at this; simpa [Mode.outWidth] using Nat.mul_le_mul_right (2*C.w m) this
    · rw [Mode.snapshot_sort _ (by omega : Mode.single.promotions ≤ u),Mode.sortLayout]
      exact .inl ⟨uniformIncoming (Mode.outWidth_pos _ (C.w_pos m)) _ H⟩

/-- Adapter for a grid whose signed-product theorem is given only for a *moved*
permutation, in the `x_i,y_(π i)` convention. Index and size bounds are needed only
on physical old links. On a singleton, use the peer's scalar nonopposition law. -/
theorem products_of_grid {P : SitePlan} {o n : Row} (pitch : ℕ → ℕ)
    (axes : ∀ {w i j}, One (P.layout o.t) w i j → i < pitch w ∧ j < pitch w)
    (one : ∀ {w i j}, One (P.layout o.t) w i j → One (P.layout n.t) w i j →
      o.slope P (atom w i j) + n.slope P (atom w i j) ≠ 0)
    (moved : ∀ (w k : ℕ) (x y : Fin k → ℕ) (π : Equiv.Perm (Fin k)),
      Function.Injective x → Function.Injective y → (∀ i, x i < pitch w ∧ y i < pitch w) →
      (∃ i, π i ≠ i) → k ≤ pitch w →
      (∀ i, One (P.layout o.t) w (x i) (y i)) → (∀ i, One (P.layout n.t) w (x i) (y (π i))) →
      (∏ i, n.slope P (atom w (x i) (y (π i)))) ≠ (-1 : FieldAt P w)^k * ∏ i, o.slope P (atom w (x i) (y i))) : Products P o n := by
  intro w k x y σ hk hs hx hy old new
  by_cases move : ∃ i, σ.symm i ≠ i
  · apply moved w k x y σ.symm hx hy (fun i => axes (old i)) move _ old new
    let f (i : Fin k) : Fin (pitch w) := ⟨x i,(axes (old i)).1⟩
    simpa using Fintype.card_le_of_injective f (fun _ _ h => hx (congrArg Fin.val h))
  · push Not at move
    have eq : σ=1 := Equiv.ext (fun i => (move (σ i)).symm.trans (σ.symm_apply_apply i))
    rw [eq,Equiv.Perm.isCycleOn_one] at hs
    have ss : Subsingleton (Fin k) := ⟨fun i j => hs (Set.mem_univ i) (Set.mem_univ j)⟩
    have h1 : k ≤ 1 := by simpa using Fintype.card_le_one_iff_subsingleton.mpr ss
    obtain rfl : k=1 := by omega
    subst σ
    have h := one (old 0) (new 0)
    let A (i : Fin 1) : FieldAt P w := o.slope P (atom w (x i) (y i))
    let B (i : Fin 1) : FieldAt P w := n.slope P (atom w (x i) (y i))
    change A 0 + B 0 ≠ 0 at h
    change (∏ i, B i) ≠ (-1 : FieldAt P w)^1 * ∏ i, A i
    rw [Fin.prod_univ_one,Fin.prod_univ_one,pow_one,neg_one_mul]; intro eq; exact h (by rw [eq,add_neg_cancel])

private theorem half_fit {L : Layout} {w : ℕ} (reg : L.Regular) (cap : ∀ e ∈ L.links, e.bits ≤ w) :
    L.half ≤ L.links.card*w := by
  calc
    L.half = ∑ s : L.xslots, s.val.bits := (E66CarryProduct.sum_widths reg.xpos).symm
    _ ≤ ∑ _ : L.xslots, w := Finset.sum_le_sum fun s _ => by
      obtain ⟨e,he,eq⟩ := Finset.mem_image.mp s.property
      rw [← eq]; exact cap e he
    _ = _ := by simp [reg.xslots_card]

/-- In the separated case erase *every* old test if desired. All new outputs are high;
only slots needed for the old macro participate. No new/old determinant is required. -/
theorem above_count {P : SitePlan} {o n : Row} {w d : ℕ} (H : Incoming (P.layout n.t) w d)
    (v : ℕ) (del : Finset Link) {U : ℕ} (hu : 0<U) (hw : wrappers P w ≤ U)
    (bd : NativeBounds P o n U) (reg : (P.layout o.t).Regular) (reg' : (P.layout n.t).Regular)
    (sep : 2*(P.layout o.t).half ≤ (P.layout n.t).half) (cap : ∀ e ∈ (P.layout o.t).links, e.bits ≤ w) :
    let G : Comparison := ⟨P,o,n,v,w,min (2*(P.layout o.t).links.card) H.b,del⟩
    G.candidates.ncard ≤ (2*U)^(16*(P.layout o.t).links.card+1) := by
  intro G
  have fit : G.top ≤ G.N*G.w := by
    change 2*(P.layout o.t).half ≤ min _ _ * w; rcases le_total (2*(P.layout o.t).links.card) H.b with le | le
    · rw [min_eq_left le,Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 (half_fit reg cap)
    · rw [min_eq_right le]; exact sep.trans_eq H.half
  let point (i : G.V) : G.Path := ⟨0,fun _ => i,none⟩
  let D : G.Cover G.V := ⟨fun i => .path (point i),by
    rintro ⟨i,p⟩ ⟨j,q⟩ eq; change i=j at eq; subst j; have hh : p=q := @Subsingleton.elim (Fin 1) _ p q; rw [hh],fun j => .inr ⟨j,(0 : Fin 1),rfl⟩⟩
  have good (i : G.V) : (D.part i).Good U := by
    have hi : i.val < H.b := i.isLt.trans_le (min_le_right ..)
    have hy := (H.q.yr _ hi).1
    have pin' : G.Anchor U (G.slot i) := by
      apply pin bd _ (sep.trans (H.half.le.trans (Nat.mul_le_mul_right _ hy)))
      rcases H.placed i.val hi with h | ⟨h,e,_⟩
      · exact .inl (.inl h)
      · exact .inr ⟨h,e,sep.trans (reg'.y_range h).1⟩
    exact ⟨pin',pin',fun j => j.elim0⟩
  exact (D.ncard_candidates hu hw fit good).trans (Nat.pow_le_pow_right (by omega) (by
    change 8*min (2*(P.layout o.t).links.card) H.b+1 ≤ _; omega))

/-- One old/new fixed-row counting problem. `w,N` in `Comparison` index a proof chart,
not the set of accepted integers. -/
abbrev fixed (P : SitePlan) (o n : Row) (v : ℕ) (del : Finset Link) : Comparison := ⟨P,o,n,v,0,0,del⟩

theorem grid_independent (P : SitePlan) (o n : Row) (v w N : ℕ) (del : Finset Link) :
    (fixed P o n v del).candidates = (Comparison.mk P o n v w N del).candidates := by
  ext a; constructor <;> intro h <;> exact ⟨h.le,h.oldAddr,h.newAddr,h.oldPass,h.newPass⟩

/-- There is a common reference width chosen *before* choosing any monitors, rows'
bounds or target. At least `r` promoted width units suffice for all the first `r`
physical upper links. Alternatively the exact `Early` placement predicate suffices
without rounding (including zero promotions). -/
theorem ordered {P : SitePlan} (C : Shape) (o n : Row) (ho : P.layout o.t=C.layout o.t)
    (hn : P.layout n.t=C.layout n.t) (ord : o.t ≤ n.t) : ∃ w : ℕ, 0<w ∧
    (∀ r, (P.layout o.t).half+r*w ≤ (P.layout n.t).half → Early (P.layout o.t) (P.layout n.t) r) ∧
    ∀ (del : Finset Link), Erasable (P.layout o.t) (P.layout n.t) del →
    ∀ (v U : ℕ), 0<U → wrappers P w ≤ U → NativeBounds P o n U → Products P o n →
      (fixed P o n v del).candidates.ncard ≤ (2*U)^(26*(P.layout o.t).links.card+1) := by
  have reg := ho ▸ C.layout_regular o.t; have reg' := hn ▸ C.layout_regular n.t
  have geom : Geometry (P.layout o.t) (P.layout n.t) := by rw [ho,hn]; exact epochs C ord
  cases geom with
  | matched w pos D =>
    refine ⟨w,pos,?_,?_⟩
    · intro r hr; by_cases h : r≤D.a
      · exact D.early_of_units pos reg ((D.enough_iff pos).mpr ⟨h,hr⟩)
      · apply early_above reg _ r; rw [D.oldHalf] at hr ⊢
        have := Nat.mul_le_mul_right w (Nat.le_of_not_ge h); omega
    · intro del hd v U hu hw bd hp
      rw [grid_independent P o n v w (2*D.a)]
      exact (D.count v del hu hw hd bd hp).trans (Nat.pow_le_pow_right (by omega)
        (show 26*D.a+1 ≤ 26*(P.layout o.t).links.card+1 by have := D.size_le_links pos; omega))
  | above w d pos H sep cap =>
    exact ⟨w,pos,fun r _ => early_above reg sep r,fun del _ v U hu hw bd _ => by
      rw [grid_independent P o n v w (min (2*(P.layout o.t).links.card) H.b)]
      exact (above_count H v del hu hw bd reg reg' sep cap).trans (Nat.pow_le_pow_right (by omega) (show 16*(P.layout o.t).links.card+1 ≤ 26*(P.layout o.t).links.card+1 by omega))⟩

/-- The actual requested monitored-prefix bound for ordered calendar epochs. -/
theorem ordered_first {P : SitePlan} (C : Shape) (o n : Row) (ho : P.layout o.t=C.layout o.t)
    (hn : P.layout n.t=C.layout n.t) (ord : o.t ≤ n.t) : ∃ w : ℕ, 0<w ∧ ∀ r,
    (Early (P.layout o.t) (P.layout n.t) r ∨ (P.layout o.t).half+r*w ≤ (P.layout n.t).half) →
    ∀ (v U : ℕ), 0<U → wrappers P w ≤ U → NativeBounds P o n U → Products P o n →
      (fixed P o n v (firstLinks (P.layout o.t) r)).candidates.ncard ≤ (2*U)^(26*(P.layout o.t).links.card+1) := by
  obtain ⟨w,pos,early,h⟩ := ordered C o n ho hn ord
  exact ⟨w,pos,fun r hr => h _ ((hr.elim id (early r)).erasable (ho ▸ C.layout_regular o.t))⟩
end E66Incidence
