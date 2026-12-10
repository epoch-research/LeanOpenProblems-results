import Submission.Proof.FiberSweepStrand

/-! A charge for genuinely broken links. Test all the approaching edges at
ONE horizontal coordinate per limiting issue. Their roots there are distinct
if their interiors are disjoint. No payment for other polar points in that
fiber, or for the number of labels on the rest of the horizontal strands. -/
namespace Research104.FiberSweep.Polar
noncomputable section
open Set Filter MvPolynomial Finset
open scoped Classical Topology
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

/-- One-sided bill at a base. Edges can have common endpoints; only shared
points with both coordinates strictly inside their horizontal domains are
excluded. The list `E` is sliced at the actual TWO base coordinates. -/
theorem broken_links {A J : Type*} [Fintype J] (l : Ultrafilter A) (F : P4) (base : A → ℝ×ℝ) {b : ℝ×ℝ}
    (bl : Tendsto base l (𝓝 b)) (left right : J → A → ℝ×ℝ) (a c : J → ℝ×ℝ)
    (al : ∀ j, Tendsto (left j) l (𝓝 (a j))) (cl : ∀ j, Tendsto (right j) l (𝓝 (c j)))
    (start : ∀ j, 0<eval (frame b (a j).1 (a j).2) (pderiv 3 F)) (stop : ∀ j, 0<eval (frame b (c j).1 (c j).2) (pderiv 3 F))
    (L : ∀ j i, Link F (base i) (left j i) (right j i)) {R : ℝ} (bound : ∀ j i u, (L j i).v u ∈ Icc (-R) R)
    (disj : ∀ i j k u, j ≠ k → u ∈ Ioo (left j i).1 (right j i).1 → u ∈ Ioo (left k i).1 (right k i).1 → (L j i).v u ≠ (L k i).v u)
    (lo hi : ℝ) (E : Finset Point) (cover : ∀ u v, issues F lo hi (frame b u v) → frame b u v ∈ E)
    (quart : ∀ u v, eval (frame b u v) F=0 → ¬(eval (frame b u v) (jet 1 F)=0 ∧ eval (frame b u v) (jet 2 F)=0 ∧ eval (frame b u v) (jet 3 F)=0))
    (fail : ∀ j, ¬Nonempty (Link F b (a j) (c j))) :
    Fintype.card J ≤ 3*(E.filter fun x => (x 0,x 1)=b).card := by
  have finite (u : ℝ) : {v : ℝ | eval (frame b u v) F=0}.Finite := by
    let P := profile (frame b u 0) F
    have z (r : ℝ) : shift (frame b u 0) r=frame b u r := by funext i; fin_cases i <;> simp [shift,frame,Function.update,Fin.reduceFinMk]
    have eq (r : ℝ) : P.eval r=eval (frame b u r) F := by rw [profile_val,z]
    by_cases empty : ∀ v, eval (frame b u v) F≠0
    · simp [empty]
    · push Not at empty; obtain ⟨v,hv⟩ := empty
      have ne : P≠0 := by
        intro h; have gate (k : ℕ) (hk : eval (frame b u v) (jet k F)≠0) := event_gates F _ hk (by norm_num : (0:ℝ)<1)
        have ex : ∃ k, eval (frame b u v) (jet k F)≠0 := by by_contra! H; exact quart u v hv ⟨H 1,H 2,H 3⟩
        obtain ⟨k,hk⟩ := ex; obtain ⟨w,_,_,_,near⟩ := gate k hk
        have no := (mem_of_mem_nhds near).1
        have sh : shift (frame b u v) w=frame b u (v+w) := by funext i; fin_cases i <;> rfl
        rw [sh,←eq,h,Polynomial.eval_zero] at no; contradiction
      exact P.roots.toFinset.finite_toSet.subset (fun v hv => Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ne).mpr ((eq v).trans hv)))
  choose u int v bad lim using fun j => (link_limit l F base _ _ bl (al j) (cl j) (start j) (stop j) finite (L j) (bound j) lo hi).resolve_left (fail j)
  let tip (j : J) := frame b (u j) (v j)
  let pool := E.filter fun x => (x 0,x 1)=b
  have into (j : J) : tip j ∈ pool := mem_filter.mpr ⟨cover _ _ (bad j),Prod.ext rfl rfl⟩
  have fibers (j₀ : J) : (univ.filter fun j => tip j=tip j₀).card ≤ 3 := by
    let I := univ.filter fun j => tip j=tip j₀
    let x := tip j₀
    have same (j : J) (hj : j ∈ I) : u j=u j₀ ∧ v j=v j₀ := by
      have e := (mem_filter.mp hj).2; exact ⟨congrFun e 2,congrFun e 3⟩
    have key : ∃ k ≤ 3, eval x (jet k F)≠0 := by
      by_contra! h; exact quart _ _ (bad j₀).1 ⟨h 1 (by decide),h 2 (by decide),h 3 (by decide)⟩
    obtain ⟨k,hk,nk⟩ := key
    obtain ⟨d,hd,e,he,gate⟩ := event_gates F x nk (by norm_num : (0:ℝ)<1)
    let Y (i : A) := frame (base i) (u j₀) (v j₀)
    have yl : Tendsto Y l (𝓝 x) := (continuous_frame.tendsto (b,(u j₀,v j₀))).comp (bl.prodMk_nhds (tendsto_const_nhds (x := (u j₀,v j₀))))
    let w (i : A) (j : J) := (L j i).v (u j₀)-v j₀
    have stay (j : J) (hj : j ∈ I) : ∀ᶠ i in (l : Filter A), (u j₀ ∈ Ioo (left j i).1 (right j i).1) ∧ w i j ∈ Icc d e := by
      have h := int j; rw [(same j hj).1] at h
      have l₁ := ((continuous_fst.tendsto _).comp (al j)).eventually_lt tendsto_const_nhds h.1
      have l₂ := tendsto_const_nhds.eventually_lt ((continuous_fst.tendsto _).comp (cl j)) h.2
      have H := lim j; rw [(same j hj).1,(same j hj).2] at H
      have z : Tendsto (fun i => w i j) l (𝓝 0) := by simpa [w] using H.sub (tendsto_const_nhds (x := v j₀))
      filter_upwards [l₁,l₂,z (Ioo_mem_nhds hd.2 he.1)] with i a' b' c'; exact ⟨⟨a',b'⟩,Ioo_subset_Icc_self c'⟩
    obtain ⟨i,atGate,stay'⟩ := ((yl.eventually gate).and ((eventually_all_finset I).mpr stay)).exists
    have inj : Set.InjOn (w i) I := by
      intro j hj j' hj' eq; by_contra ne; apply disj i j j' _ ne (stay' j hj).1 (stay' j' hj').1; exact sub_left_inj.mp eq
    rw [show (univ.filter fun j => tip j=tip j₀)=I from rfl,←card_image_of_injOn inj]
    apply Nat.le_trans _ hk; apply atGate.2.2; intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy; refine ⟨(stay' j hj).2,?_⟩
    have sh : shift (Y i) (w i j)=frame (base i) (u j₀) ((L j i).v (u j₀)) := by
      funext a; fin_cases a <;> dsimp [Y,shift,frame,w,Function.update,Fin.reduceFinMk]; ring
    rw [sh]; have z := (L j i).zero (u j₀); rwa [clampU_of_mem (Ioo_subset_Icc_self (stay' j hj).1)] at z
  have bill := card_le_mul_card_image (univ : Finset J) 3 (f := tip) (fun x hx => by obtain ⟨j,_,rfl⟩ := mem_image.mp hx; exact fibers j)
  simpa using bill.trans (Nat.mul_le_mul_left 3 (card_le_card (image_subset_iff.mpr (fun j _ => into j))))

end
end Research104.FiberSweep.Polar
