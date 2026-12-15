import Submission.Finite
/-! # Dimensions and covers of linear sections of the quadric -/
noncomputable section
namespace Erdos1083.Inc
open Module Finset
variable {I : Type} [Fintype I] {Q : Form I} {A B C T : Family I} {d a b k : ℕ} {L D ε : ℝ}

private lemma fill_hyperplane {U X : P I} {x : I → ℝ} (hu : U ≤ X)
    (hd : finrank ℝ X ≤ finrank ℝ U + 1) (hx : x ∈ X) (hn : x ∉ U) :
    U ⊔ Submodule.span ℝ {x} = X := by
  apply Submodule.eq_of_le_of_finrank_le
    (sup_le hu ((Submodule.span_singleton_le_iff_mem _ _).mpr hx))
  rwa [Submodule.finrank_sup_span_singleton hn]

/-- A null hyperplane would make the radical have codimension at most two:
inside the hyperplane, only orthogonality to the extra vector is needed. -/
private lemma proper_iso_rank {X U : P I} {s : ℕ} (h : Q.IsSymm) (hx : Label Q X s)
    (hu : U < X) (hi : IsoPlane Q U) : finrank ℝ U ≤ s := by
  have hd := Submodule.finrank_lt_finrank_of_lt hu
  rcases hx.cases with ⟨_,he⟩ | ⟨hr,he⟩
  · omega
  by_contra! hn
  obtain ⟨x,hx',hxU⟩ := SetLike.exists_of_lt hu
  have e := fill_hyperplane hu.le (by omega) hx' hxU
  let l : Space I ℝ →ₗ[ℝ] ℝ := Q x
  have hl : U ⊓ LinearMap.ker l ≤ rad Q X := by
    intro z hz
    refine ⟨hu.le hz.1,?_⟩
    change X ≤ LinearMap.ker (Q z)
    rw [← e]
    exact sup_le (hi z hz.1) ((Submodule.span_singleton_le_iff_mem _ _).mpr
      ((h.eq z x).trans hz.2))
  have := Submodule.finrank_mono hl
  have := U.finrank_sup_add_finrank_inf_eq (LinearMap.ker l)
  have := Submodule.finrank_le (U ⊔ LinearMap.ker l)
  have := l.finrank_range_add_finrank_ker
  have hq := (LinearMap.range l).finrank_le
  rw [finrank_self] at hq
  omega

lemma label_sub {X Y : P I} {s t : ℕ} (h : Q.IsSymm) (hx : Label Q X s) (hy : Label Q Y t)
    (hl : X ≤ Y) : X = Y ∧ s = t ∨ s < t := by
  rcases hl.eq_or_lt with rfl | lt
  · refine Or.inl ⟨rfl,?_⟩
    by_cases hi : IsoPlane Q X
    · exact Nat.add_right_cancel ((hx.null hi).symm.trans (hy.null hi))
    · exact Nat.add_right_cancel ((hx.quad hi).2.symm.trans (hy.quad hi).2)
  right
  by_cases hi : IsoPlane Q X
  · have := proper_iso_rank h hy lt hi
    have := hx.null hi
    omega
  · have := (hx.quad hi).2
    have := hy.size
    have := Submodule.finrank_lt_finrank_of_lt lt
    omega

/-- A proper linear section of a label has strictly smaller section dimension. -/
lemma partial_rank {X U : P I} {s : ℕ} (h : Q.IsSymm) (hx : Label Q X s) (hu : U < X) :
    finrank ℝ U ≤ s ∨ (finrank ℝ U ≤ s+1 ∧ ¬IsoPlane Q U) := by
  by_cases hi : IsoPlane Q U
  · exact Or.inl (proper_iso_rank h hx hu hi)
  · have := hx.size
    have := Submodule.finrank_lt_finrank_of_lt hu
    exact Or.inr ⟨by omega,hi⟩

omit [Fintype I] in
/-- Complete a nonradical null direction to a hyperbolic pair. -/
private lemma null_partner (h : Q.IsSymm) {V : P I} {x : I → ℝ} (hx : x ∈ V)
    (hx0 : Q x x = 0) (hn : x ∉ ann Q V) : ∃ y ∈ V, Q y y = 0 ∧ Q x y ≠ 0 := by
  rw [mem_ann] at hn
  push Not at hn
  obtain ⟨z,hz,hxz⟩ := hn
  refine ⟨_,V.sub_mem (V.smul_mem (2 * Q x z) hz) (V.smul_mem (Q z z) hx),?_,?_⟩
  · simp only [Q.sub_left,Q.sub_right,Q.smul_left,Q.smul_right,h.eq z x,hx0]
    ring
  · rw [Q.sub_right,Q.smul_right,Q.smul_right,hx0,mul_zero,sub_zero]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hxz) hxz

/-- The radical and a nonradical null direction span a totally null plane. -/
private lemma null_extension (h : Q.IsSymm) {V : P I} {x : I → ℝ} (hx : x ∈ V)
    (hx0 : Q x x = 0) (hn : x ∉ ann Q V) :
    ∃ M : P I, x ∈ M ∧ IsoPlane Q M ∧ rad Q V ≤ M ∧ M < V ∧
      finrank ℝ M = finrank ℝ (rad Q V) + 1 := by
  have hr : Perp Q (rad Q V) V := (show rad Q V ≤ ann Q V from inf_le_right)
  have hl := (Submodule.span_singleton_le_iff_mem _ _).mpr hx
  have hi : IsoPlane Q (Submodule.span ℝ {x}) := by
    intro y hy z hz
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [Q.smul_left,Q.smul_right,hx0,mul_zero,mul_zero]
  have hir : IsoPlane Q (rad Q V) := hr.sub le_rfl inf_le_left
  have hm := hir.sup h hi (hr.sub le_rfl hl)
  refine ⟨_,Submodule.mem_sup_right (Submodule.mem_span_singleton_self x),hm,le_sup_left,
    lt_of_le_not_ge (sup_le inf_le_left hl) ?_,Submodule.finrank_sup_span_singleton ?_⟩
  · intro he
    exact hn ((hm.sub he) _ hx)
  · exact fun hh => hn hh.2

/-- In rank at most two every label is linear, since restriction cannot raise rank. -/
private lemma linear_of_low_rank {V X : P I} {s : ℕ}
    (hr : finrank ℝ V ≤ finrank ℝ (rad Q V) + 2) (hx : Label Q X s) (hl : X ≤ V) :
    IsoPlane Q X := by
  by_contra hn
  have := (hx.quad hn).1
  have hsub : X ⊓ rad Q V ≤ rad Q X :=
    le_inf inf_le_left (inf_le_right.trans (inf_le_right.trans (ann_anti Q hl)))
  have := Submodule.finrank_mono hsub
  have := X.finrank_sup_add_finrank_inf_eq (rad Q V)
  have := Submodule.finrank_mono (show X ⊔ rad Q V ≤ V from sup_le hl inf_le_left)
  omega

omit [Fintype I] in
private lemma le_one_of_two {X M N : P I} (hc : ∀ z ∈ X, z ∈ M ∨ z ∈ N) :
    X ≤ M ∨ X ≤ N := by
  by_cases hm : X ≤ M
  · exact Or.inl hm
  obtain ⟨x,hx,hxm⟩ := SetLike.not_le_iff_exists.mp hm
  have hxn := (hc x hx).resolve_left hxm
  right
  intro z hz
  rcases hc z hz with hzm | hzn
  · have hs := (hc _ (X.add_mem hx hz)).resolve_left (fun he =>
      hxm (by simpa using M.sub_mem he hzm))
    simpa using N.sub_mem hs hxn
  · exact hzn

/-- A nonradical null direction in rank at most two gives two linear components
covering the null cone, hence also covering all labels. -/
private lemma split_low_rank (h : Q.IsSymm) {V : P I} {x : I → ℝ}
    (hr : finrank ℝ V ≤ finrank ℝ (rad Q V) + 2) (hx : x ∈ V) (hx0 : Q x x = 0)
    (hn : x ∉ ann Q V) :
    ∃ T : Family I, T.card ≤ 2 ∧
      (∀ M ∈ T, IsoPlane Q M ∧ rad Q V ≤ M ∧ M < V ∧ finrank ℝ M = finrank ℝ (rad Q V) + 1) ∧
      ∀ (X : P I) (s : ℕ), Label Q X s → X ≤ V → ∃ M ∈ T, X ≤ M := by
  obtain ⟨y,hy,hy0,hxy⟩ := null_partner h hx hx0 hn
  obtain ⟨M,hxM,hiM,hrM,hMV,hdM⟩ := null_extension h hx hx0 hn
  obtain ⟨N,hyN,hN⟩ := null_extension h hy hy0 (fun he =>
    hxy ((h.eq x y).trans (mem_ann.mp he _ hx)))
  have eq := fill_hyperplane hMV.le (by omega) hy (fun he => hxy (hiM _ hxM _ he))
  have cover (z : I → ℝ) (hz : z ∈ V) (hz0 : Q z z = 0) : z ∈ M ∨ z ∈ N := by
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp (eq.ge hz)
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
    by_cases ht : t = 0
    · left; simpa [ht] using hu
    have huy : Q u y = 0 := by
      simp only [Q.add_left,Q.add_right,Q.smul_left,Q.smul_right,hiM u hu u hu,hy0,h.eq y u] at hz0
      apply mul_left_cancel₀ ht
      rw [mul_zero]
      linarith only [hz0]
    have hur : u ∈ rad Q V := by
      refine ⟨hMV.le hu,?_⟩
      change V ≤ LinearMap.ker (Q u)
      rw [← eq]
      exact sup_le (hiM _ hu) ((Submodule.span_singleton_le_iff_mem _ _).mpr huy)
    exact Or.inr (N.add_mem (hN.2.1 hur) (N.smul_mem t hyN))
  refine ⟨{M,N},card_le_two,?_,?_⟩
  · intro W hW
    simp only [mem_insert,mem_singleton] at hW
    rcases hW with rfl | rfl
    · exact ⟨hiM,hrM,hMV,hdM⟩
    · exact hN
  · intro X s hl hX
    have hi := linear_of_low_rank hr hl hX
    rcases le_one_of_two (fun z hz => cover z (hX hz) (hi _ hz _ hz)) with hm | hn
    · exact ⟨M,by simp,hm⟩
    · exact ⟨N,by simp,hn⟩

/-- Cover labels in an arbitrary low-rank section by at most two components. -/
lemma section_cover (h : Q.IsSymm) {U : P I}
    (hr : finrank ℝ U + k ≤ d+1 ∨ (finrank ℝ U + k ≤ d+2 ∧ ¬IsoPlane Q U)) :
    ∃ T : Family I, T.card ≤ 2 ∧ (∀ M ∈ T, ∃ j, j+k ≤ d ∧ Label Q M j) ∧
      ∀ (X : P I) (s : ℕ), Label Q X s → X ≤ U → ∃ M ∈ T, X ≤ M := by
  let V : P I := Submodule.span ℝ {x | x ∈ U ∧ Q x x = 0}
  have hVU : V ≤ U := Submodule.span_le.mpr fun _ hx => hx.1
  have inside {X : P I} {s : ℕ} (hx : Label Q X s) (hl : X ≤ U) : X ≤ V :=
    hx.span.ge.trans (Submodule.span_le.mpr fun _ hz => Submodule.subset_span ⟨hl hz.1,hz.2⟩)
  by_cases hzero : finrank ℝ V = 0
  · refine ⟨∅,by simp,by simp,?_⟩
    intro X s hx hl
    have := hx.size.1.trans (Submodule.finrank_mono (inside hx hl))
    omega
  have hsp : Submodule.span ℝ {x | x ∈ V ∧ Q x x = 0} = V := by
    refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.1) (Submodule.span_le.mpr ?_)
    exact fun _ hx => Submodule.subset_span ⟨Submodule.subset_span hx,hx.2⟩
  have hd := Submodule.finrank_mono hVU
  by_cases good : IsoPlane Q V ∨ finrank ℝ (rad Q V) + 3 ≤ finrank ℝ V
  · refine ⟨{V},by simp,?_,fun _ _ hx hl => ⟨V,by simp,inside hx hl⟩⟩
    intro M hm
    rw [mem_singleton.mp hm]
    rcases good with hi | hrank
    · refine ⟨finrank ℝ V - 1,?_,⟨Or.inl ⟨hi,by omega⟩,hsp⟩⟩
      rcases hr with hr | ⟨hr,hn⟩
      · omega
      have := Submodule.finrank_lt_finrank_of_lt (hVU.lt_of_ne fun he => hn (he ▸ hi))
      omega
    · exact ⟨finrank ℝ V - 2,by omega,⟨Or.inr ⟨hrank,by omega⟩,hsp⟩⟩
  obtain ⟨hi,hrank⟩ := not_or.mp good
  obtain ⟨x,hx,hx0,hn⟩ : ∃ x ∈ V, Q x x = 0 ∧ x ∉ ann Q V := by
    by_contra! he
    exact hi (hsp.ge.trans (Submodule.span_le.mpr fun _ hz => he _ hz.1 hz.2))
  obtain ⟨T,ht,ok,cov⟩ := split_low_rank h (by omega) hx hx0 hn
  refine ⟨T,ht,?_,fun X s hx hl => cov X s hx (inside hx hl)⟩
  intro M hm
  obtain ⟨hiM,_,hlt,he⟩ := ok M hm
  have := Submodule.finrank_lt_finrank_of_lt hlt
  refine ⟨finrank ℝ (rad Q V),by omega,⟨Or.inl ⟨hiM,he⟩,?_⟩⟩
  exact le_antisymm (Submodule.span_le.mpr fun _ hz => hz.1)
    (fun z hz => Submodule.subset_span ⟨hz,hiM z hz z hz⟩)

/-- The dual of a null label of vector dimension d. -/
lemma terminal_cover (h : Split Q d) {X : P I} (hi : IsoPlane Q X) (hd : finrank ℝ X = d) :
    ∃ T : Family I, T.card ≤ 2 ∧ (∀ M ∈ T, MaxIso Q d M ∧ X ≤ M) ∧
      ∀ (Y : P I) (s : ℕ), Label Q Y s → Perp Q X Y → ∃ M ∈ T, Y ≤ M := by
  have ho (M : P I) : DefOver ⊤ M := by simp [DefOver,Over]
  have form : BOver ⊤ Q := by simp [BOver]
  obtain ⟨M,hiM,hdM⟩ := h.max
  obtain ⟨N,_,hiN,hdN,hXN⟩ := max_through h.dim h.nd h.sym form (ho M) hiM hdM (ho X) hi
  have hlt : X < N := hXN.lt_of_ne fun he => by rw [he] at hd; omega
  obtain ⟨x,hx,hxX⟩ := SetLike.exists_of_lt hlt
  have hxU : x ∈ ann Q X := fun _ hz => hiN _ hx _ (hXN hz)
  have hn : x ∉ ann Q (ann Q X) := by rwa [ann_ann h.nd h.sym X]
  have er : rad Q (ann Q X) = X := by
    rw [rad,ann_ann h.nd h.sym,inf_eq_right.mpr (show X ≤ ann Q X from hi)]
  have hr : finrank ℝ (ann Q X) ≤ finrank ℝ (rad Q (ann Q X)) + 2 := by
    rw [er]
    have := h.dim
    have := ann_finrank h.nd X
    omega
  obtain ⟨T,ht,ok,cov⟩ := split_low_rank h.sym hr hxU (hiN _ hx _ hx) hn
  refine ⟨T,ht,?_,fun Y s hy hp => cov Y s hy (hp.swap h.sym)⟩
  intro W hw
  obtain ⟨hiW,hl,_,he⟩ := ok W hw
  rw [er] at hl he
  exact ⟨⟨hiW,by omega⟩,hl⟩

end Erdos1083.Inc
