import Submission.OrdinaryRosterAPI29

/-! # Passing honest finite drawings to shifted or selected observers -/
namespace Erdos101.Ordinary29
open Set MeasureTheory Function Classical
noncomputable section

variable {I J : Type*}

def Sample.reroot (D : Sample I J) (v : Plane) : Sample I J where
  coeff := fun i => shiftLine v (D.coeff i)
  pos := fun e => D.pos e - v
  edge := D.edge

theorem shiftLine_injective (v : Plane) : Injective (shiftLine v) := by
  intro l k h
  have hm := congrArg (fun t : Plane => t.1) h
  change l.1 = k.1 at hm
  have hb : l.2 + l.1*v.1-v.2 = k.2 + k.1*v.1-v.2 := congrArg Prod.snd h
  exact Prod.ext hm (by rw [hm] at hb; linarith)

theorem dist_shiftLine_le (v l k : Plane) :
    dist (shiftLine v l) (shiftLine v k) ≤ (1+|v.1|)*dist l k := by
  have hm : |l.1-k.1| ≤ dist l k := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
  have hb : |l.2-k.2| ≤ dist l k := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
  rw [Prod.dist_eq, max_le_iff]; constructor
  · change |l.1-k.1| ≤ _
    nlinarith only [hm,mul_nonneg (abs_nonneg v.1) (dist_nonneg (x:=l) (y:=k))]
  · change |l.2+l.1*v.1-v.2-(k.2+k.1*v.1-v.2)| ≤ _
    rw [show l.2+l.1*v.1-v.2-(k.2+k.1*v.1-v.2) = (l.2-k.2)+(l.1-k.1)*v.1 by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]; nlinarith only [hb,mul_le_mul_of_nonneg_right hm (abs_nonneg v.1)]

theorem DualCap.shift {S : Finset I} {z : I → Plane} (h : DualCap S z) (v : Plane) :
    DualCap S (fun i => shiftLine v (z i)) := by
  classical
  obtain ⟨hphys,hpara⟩ := (dualCap_iff _ _).mp h
  apply (dualCap_iff _ _).mpr; refine ⟨fun p => ?_, hpara⟩
  refine (Finset.card_le_card ?_).trans (hphys (p+v))
  intro i hi; obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hi; refine Finset.mem_filter.mpr ⟨hi,?_⟩
  exact (onLine_shift v _ (p+v)).mp (by simpa using hp)

/-- Unit suspension must shift the numerical drawings too. The same ambient affine change of
chart preserves all their incidences, separation and the dual cap including parallel families. -/
theorem Sample.CapLift.reroot {D : Sample I J} (h : D.CapLift) (v : Plane) : (D.reroot v).CapLift := by
  intro S F hcl ε hε
  have hd : 0 < 1+|v.1| := by positivity
  let η := ε/(1+|v.1|)
  have small : η ≤ ε := (div_le_iff₀ hd).2 (by nlinarith only [mul_nonneg hε.le (abs_nonneg v.1)])
  obtain ⟨z,w,hz,hw,inz,inw,hi,hcap⟩ := h S F hcl η (div_pos hε hd)
  refine ⟨fun i => shiftLine v (z i),fun e => w e-v,?_,?_,?_,?_,?_,hcap.shift v⟩
  · intro i hS; apply (dist_shiftLine_le _ _ _).trans_lt
    rw [mul_comm]; exact (lt_div_iff₀ hd).mp (hz i hS)
  · intro e hF; change dist (w e-v) (D.pos e-v) < ε
    rw [dist_sub_right]; exact (hw e hF).trans_le small
  · exact fun _ hi _ hj hij => inz hi hj (shiftLine_injective v hij)
  · exact fun _ hi _ hj hij => inw hi hj (sub_left_inj.mp hij)
  · intro e hF k; exact (onLine_shift v _ _).2 (hi e hF k)

/-- A single finite-source matching certificate, e.g. from tagged finite views. The label
injections live ONLY on the tested finite sets (possibly empty), so no global map of an
infinite roster to a finite patch is requested. `alias` is shared across ALL true occurrences. -/
structure StencilMatch (D : Sample I J) (S : Finset I) (F : Finset J)
    (closed : ∀ e ∈ F, ∀ k, D.edge e k ∈ S) (ε : ℝ) where
  n : ℕ
  r : ℕ
  source : Sample (Fin n) (Fin r)
  line : S ↪ Fin n
  mark : F ↪ Fin r
  alias_eq : ∀ (e : F) k, line ⟨D.edge e k,closed e e.property k⟩ = source.edge (mark e) k
  near_line : ∀ i : S, dist (source.coeff (line i)) (D.coeff i) < ε
  near_mark : ∀ e : F, dist (source.pos (mark e)) (D.pos e) < ε
  distinct_lines : Injective source.coeff
  distinct_marks : Injective source.pos
  meet : ∀ e k, OnLine (source.coeff (source.edge e k)) (source.pos e)
  cap : DualCap Finset.univ source.coeff

/-- Erase finite-source names *after* simultaneous matching. Neither the cap nor the two
injections in `StencilMatch` follow from a weak limit of coordinates alone. -/
theorem Sample.capLift_of_matches (D : Sample I J)
    (hm : ∀ S F cl ε, 0 < ε → Nonempty (StencilMatch D S F cl ε)) : D.CapLift := by
  classical
  intro S F cl ε hε
  obtain ⟨W⟩ := hm S F cl ε hε
  let z (i : I) : Plane := if hi : i ∈ S then W.source.coeff (W.line ⟨i,hi⟩) else D.coeff i
  let w (e : J) : Plane := if he : e ∈ F then W.source.pos (W.mark ⟨e,he⟩) else D.pos e
  have Zi (i : I) (hi : i ∈ S) : z i = W.source.coeff (W.line ⟨i,hi⟩) := dif_pos hi
  have We (e : J) (he : e ∈ F) : w e = W.source.pos (W.mark ⟨e,he⟩) := dif_pos he
  refine ⟨z,w,fun i hi => (Zi i hi) ▸ W.near_line ⟨i,hi⟩,
    fun e he => (We e he) ▸ W.near_mark ⟨e,he⟩,?_,?_,?_,?_⟩
  · intro i hi j hj hij; rw [Zi _ hi,Zi _ hj] at hij
    exact congrArg Subtype.val (W.line.injective (W.distinct_lines hij))
  · intro e he f hf hef; rw [We _ he,We _ hf] at hef
    exact congrArg Subtype.val (W.mark.injective (W.distinct_marks hef))
  · intro e he k; rw [Zi _ (cl e he k),We _ he,W.alias_eq ⟨e,he⟩ k]; exact W.meet _ _
  · intro a b d hab
    let s := S.filter (fun i => a*(z i).1+b*(z i).2=d)
    let t := Finset.univ.filter (fun i => a*(W.source.coeff i).1+b*(W.source.coeff i).2=d)
    have mem (i : s) := Finset.mem_filter.mp i.property
    let f (i : s) : t := ⟨W.line ⟨i.val,(mem i).1⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by rw [← Zi _ (mem i).1]; exact (mem i).2⟩⟩
    apply (Finset.card_le_card_of_injective (f := f) ?_).trans (W.cap a b d hab)
    intro i j hij
    exact Subtype.ext (congrArg (fun a : S => (a : I)) (W.line.injective (congrArg (fun a : t => (a : Fin W.n)) hij)))

variable {Ω Γ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [AddGroup Γ] [MeasurableSpace Γ] [AddAction Γ Ω] {v : Γ →+ Plane} {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- #5 gives the total permutation. This restricted equivalence never counts padding. -/
def NameMove.activeEquiv {L : Ω → Set ℕ} (N : NameMove (Γ := Γ) L) (g : Γ) (x : Ω) :
    L x ≃ L (g +ᵥ x) := (N.perm g x).subtypeEquiv (fun i => (N.live g x i).symm)

theorem OrdinaryModel.edge_pullback (D : OrdinaryModel v P) (g : Γ) (x : Ω) (e : ℕ)
    (he : e ∈ D.layout.event (g +ᵥ x)) (k : Fin 4) :
    (D.lineMove.perm g x).symm (D.layout.edge (g +ᵥ x) e k) =
      D.layout.edge x ((D.eventMove.perm g x).symm e) k := by
  let j := (D.eventMove.perm g x).symm e
  have hj : D.eventMove.perm g x j = e := Equiv.apply_symm_apply _ _
  have h := D.edge_cov g x j ((D.eventMove.live _ _ _).mp (hj ▸ he)) k
  rw [hj] at h; exact (D.lineMove.perm g x).symm_apply_eq.mpr h

/-- Regression: every affine point sees at most one of these five horizontal graphs. They
are nevertheless collinear in the dual chart. A physical-point-only cap is insufficient. -/
theorem five_parallel : let z : Fin 5 → Plane := fun i => (0,i.val)
    (∀ p : Plane, (Finset.univ.filter (fun i => OnLine (z i) p)).card ≤ 1) ∧
    ¬ DualCap Finset.univ z := by
  dsimp only; constructor
  · intro p; apply Finset.card_le_one.mpr; intro a ha b hb
    have h₁ : (a.val:ℝ) = p.2 := by simpa [OnLine] using (Finset.mem_filter.mp ha).2
    have h₂ : (b.val:ℝ) = p.2 := by simpa [OnLine] using (Finset.mem_filter.mp hb).2
    exact Fin.ext (by exact_mod_cast h₁.trans h₂.symm)
  · intro h; have hf := h 1 0 0 (Or.inl one_ne_zero); simp at hf
end
end Erdos101.Ordinary29
