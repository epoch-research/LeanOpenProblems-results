import Submission.E101.Additive.Pivot

/-! A homogeneous-representative interface to the local chart theorem. The
redraw need not use the chart normalization; only the actual marked ray
incidences and equality of rays on shared packets are tested. -/
noncomputable section
namespace E101.Terminal.Pivot
open Role Matrix Filter Set Topology

def physical (p : Point ℝ) : Banks := wire p 0

def fromColumns (p : Point ℝ) (Y : Banks) : State := fun r i =>
  let j : Slot r := ⟨i.val/2,by omega⟩
  let v := chart r (level r j) (if i.val%2=0 then 0 else 1)
  nrm (Y r j) (p.eval v.1) (p.eval v.2) / Y r j (normIndex r)

@[simp] theorem physical_normal (p : Point ℝ) (r) (j : Slot r) : physical p r j (normIndex r)=1 := by
  cases r <;> simp +decide [physical,wire_origin,normIndex,pWire,qWire]

@[simp] theorem from_physical (p : Point ℝ) : fromColumns p (physical p) = 0 := by
  funext r i; unfold fromColumns; dsimp only
  generalize (if i.val%2=0 then (0:Expr) else 1)=w
  rw [physical_normal,div_one]; cases r <;> simp +decide [physical,wire_origin,nrm,pWire,qWire,chart]; ring

private theorem eval_cont (r) (j : Slot r) (k : Fin 3) : Continuous (fun Y : Banks => Y r j k) :=
  (continuous_apply k).comp ((continuous_apply j).comp (continuous_apply r))

theorem from_continuous (p : Point ℝ) : ContinuousAt (fromColumns p) (physical p) := by
  apply continuousAt_pi.mpr; intro r; apply continuousAt_pi.mpr; intro i
  unfold fromColumns nrm; dsimp only; apply ContinuousAt.div
  · fun_prop
  · exact (eval_cont ..).continuousAt
  · simp

theorem from_normalize (p : Point ℝ) (Y : Banks) (r) (j : Slot r) (nz : Y r j (normIndex r) ≠ 0) :
    Y r j (normIndex r) • wire p (fromColumns p Y) r j = Y r j := by
  have E (k : Fin 2) : endL r j k (fromColumns p Y) =
      let v := chart r (level r j) (if k=0 then 0 else 1)
      nrm (Y r j) (p.eval v.1) (p.eval v.2) / Y r j (normIndex r) := by
    change fromColumns p Y r (endIdx j k) = _; unfold fromColumns
    have e : (⟨(endIdx j k).val/2,by have := (endIdx j k).isLt; omega⟩ : Slot r)=j := Fin.ext (by dsimp [endIdx]; omega)
    have f : (endIdx j k).val%2=0 ↔ k=0 := by change (2*j.val+k.val)%2=0 ↔ k=0; omega
    simp only [e,f]
  cases r <;> funext k <;> fin_cases k <;> simp +decide [wire,slope,E,chart,normIndex,nrm,qWire] at nz ⊢ <;>
    field_simp [nz] <;> ring

/-- Chart coordinates are unchanged by independent nonzero ray scalings. -/
theorem from_shared {p q : Point ℝ} {Y Z : Banks} {r} (h : Shared p q r)
    (same : ∀ j, ∃ a : ℝ, a ≠ 0 ∧ Z r j = a • Y r j) : fromColumns p Y r = fromColumns q Z r := by
  funext i; let j : Slot r := ⟨i.val/2,by omega⟩
  obtain ⟨a,ha,e⟩ := same j
  unfold fromColumns; dsimp only; change _ = nrm (Z r j) _ _ / Z r j (normIndex r)
  have scal (X Y' : ℝ) : nrm (a • Y r j) X Y' = a * nrm (Y r j) X Y' := by simp [nrm]; ring
  rw [e,scal,Pi.smul_apply,smul_eq_mul,mul_div_mul_left _ _ ha]
  by_cases k : i.val%2=0 <;> cases r <;> simp +decide [chart,qWire,Point.eval,h.level,h.1,j,k]

private theorem det_scale (a b c : Vec) (x y z : ℝ) : Matrix.det (Matrix.of ![x • a,y • b,z • c]) =
    x*y*z * Matrix.det (Matrix.of ![a,b,c]) := by rw [det_fin_three,det_fin_three]; simp; ring

def marked (Y : Banks) := ∀ b i, Matrix.det (Matrix.of ![Y A (slot A i), Y B (slot B i), Y (out b) (slot (out b) i)]) = 0

theorem marked_from {p : Point ℝ} {Y : Banks} (nz : ∀ r j, Y r j (normIndex r) ≠ 0) (h : marked Y) :
    incidences p (fromColumns p Y) = 0 := by
  funext b i; have e := h b i
  rw [← from_normalize p Y A _ (nz A _),← from_normalize p Y B _ (nz B _),
    ← from_normalize p Y (out b) _ (nz (out b) _),det_scale] at e
  exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero (mul_ne_zero (nz _ _) (nz _ _)) (nz _ _))

/-- Transfer the model image without fixing the scales in the input redraw. -/
theorem redraw_local {I : Type} [Fintype I] (p : I → Point ℝ)
    (localImage : ∀ᶠ w in 𝓝 (0 : I → State), Agrees p w → (∀ i, incidences (p i) (w i)=0) → AdditiveImage p w) :
    ∀ᶠ Y in 𝓝 (fun i => physical (p i)),
      (∀ i j r, Shared (p i) (p j) r → ∀ k, ∃ a : ℝ, a ≠ 0 ∧ Y j r k = a • Y i r k) →
      (∀ i, marked (Y i)) → HasColumns p Y := by
  let F (Y : I → Banks) (i) := fromColumns (p i) (Y i)
  have hc : ContinuousAt F (fun i => physical (p i)) := continuousAt_pi.mpr fun i =>
    (from_continuous (p i)).comp_of_eq (continuous_apply (A := fun _ : I => Banks) i).continuousAt rfl
  have b : F (fun i => physical (p i)) = 0 := funext fun _ => from_physical _
  have hn : ∀ᶠ Y in 𝓝 (fun i => physical (p i)), ∀ i r j, Y i r j (normIndex r) ≠ 0 := by
    apply eventually_all.mpr; intro i; apply eventually_all.mpr; intro r; apply eventually_all.mpr; intro j
    apply ContinuousAt.eventually_ne
    · exact ((eval_cont r j _).comp (continuous_apply i)).continuousAt
    · simp
  filter_upwards [hn,hc.tendsto (b ▸ localImage)] with Y nz loc; intro same inc
  obtain ⟨G,U,glue,laws,rep⟩ := loc (fun i j r hs => from_shared hs (same i j r hs))
    (fun i => marked_from (nz i) (inc i))
  refine ⟨G,U,glue,laws,?_⟩; intro i r j
  obtain ⟨a,ha,e⟩ := rep i r j
  refine ⟨a / Y i r j (normIndex r),div_ne_zero ha (nz i r j),?_⟩
  conv_lhs => arg 2; rw [← from_normalize (p i) (Y i) r j (nz i r j)]
  rwa [smul_smul,div_mul_cancel₀ _ (nz i r j)]

/-- Homogeneous version of `terminal_local_image`. The physical values of all
representatives are specified; the output relation is invariant under their
independent nonzero rescalings. -/
theorem terminal_redraw {z : ℝ} (hz : z ≠ 0) (h1 : z ≠ 1) (P : Polynomial ℤ)
    (root : P.eval₂ (Int.castRingHom ℝ) z = 0) (simple : P.derivative.eval₂ (Int.castRingHom ℝ) z ≠ 0) :
    ∃ S : Finset ℝ, (∀ x ∈ S, x ∈ Subfield.closure ({z} : Set ℝ)) ∧ 0 ∈ S ∧ 1 ∈ S ∧
      gridPoly z S ≠ 0 ∧ ∀ v : Values S, MvPolynomial.eval v (gridPoly z S) ≠ 0 →
        let p := occurrence z v
        ∀ᶠ Y in 𝓝 (fun i => physical (p i)),
          (∀ i j r, Shared (p i) (p j) r → ∀ k, ∃ a : ℝ, a ≠ 0 ∧ Y j r k = a • Y i r k) →
          (∀ i, marked (Y i)) → HasColumns p Y := by
  obtain ⟨S,inK,zS,oS,proper,prom⟩ := terminal_local_image hz h1 P root simple
  exact ⟨S,inK,zS,oS,proper,fun v hv => redraw_local _ (prom v hv)⟩

end E101.Terminal.Pivot
