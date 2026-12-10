import Submission.Cocycle21

/-! Deterministic actual-world adapter for the orbit quotients of Coherent
rank pointers. Frames carry only their raw one-step data; the annular web,
its unary drifts and rates, and the entire retained clock are constructed. -/
namespace Erdos101.Seed.Ordinal
open Filter ClockChange MeasureTheory Function
open scoped Classical ENNReal Topology
noncomputable section

lemma lattice_sub (a b : Rank) : lattice (a-b) = lattice a - lattice b := by apply Complex.ext <;> simp [lattice]

/-- The signed clock used by the four slots of the sheared rank chart. -/
def stamp (i : Fin 4) (z : Rank) : ℤ := if i=0 then z.2 else -z.1

lemma abs_stamp (i : Fin 4) (a b : Rank) : |((stamp i a:ℝ) - (stamp i b:ℝ))| ≤ ‖lattice a-lattice b‖ := by
  unfold stamp; split_ifs
  · exact Complex.abs_im_le_norm (lattice a-lattice b)
  · push_cast; rw [neg_sub_neg,abs_sub_comm]; exact Complex.abs_re_le_norm (lattice a-lattice b)

lemma perm_signed {E : Type*} (s : Equiv.Perm E) (t : ℤ) :
    iter s s.symm t = ⇑(s^t) := by
  cases t with
  | ofNat n => exact (Equiv.Perm.coe_pow s n).symm
  | negSucc n =>
    rw [Int.negSucc_eq, zpow_neg,← Nat.cast_succ,zpow_natCast,← inv_pow,Equiv.Perm.coe_pow,Equiv.Perm.coe_inv]
    rfl

lemma abs_transport {f : ℤ → ℤ} (hf : StrictMono f) (t : ℤ) : |t| ≤ |f t - f 0| := by
  have h (u : ℤ) (n : ℕ) : (n:ℤ) ≤ f (u+n)-f u := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hf (show u+n < u+(n+1:ℕ) by omega); omega
  rcases le_total 0 t with ht | ht
  · lift t to ℕ using ht
    simpa only [zero_add,abs_of_nonneg (Nat.cast_nonneg (α:=ℤ) t),abs_of_nonneg (sub_nonneg.mpr (hf.monotone (Nat.cast_nonneg t)))] using (h 0 t)
  · have ha := h t (-t).toNat
    have eq : ((-t).toNat:ℤ) = -t := Int.toNat_of_nonneg (by omega)
    rw [eq,add_neg_cancel] at ha
    rwa [abs_of_nonpos ht,abs_of_nonpos (sub_nonpos.mpr (hf.monotone ht)),neg_sub]

/-- (The expected `row_eq_iff` and `seen_iff_chain` are combined in `same`.)
No derivative, real realization, or global finiteness hypothesis on the row
families is present. -/
structure Frame {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (C : Chain Ω (Fin 4) μ)
    (shift : Rank → Ω → Ω) (x : Ω) (E : Type*) (Row : Fin 4 → Type*) where
  site : E → Rank
  inj : Injective site
  perm : Fin 4 → Equiv.Perm E
  row (i : Fin 4) : E → Row i
  surj (i) : Surjective (row i)
  same (i e f) : row i e = row i f ↔ (∃ n : ℕ, (perm i : E → E)^[n] e = f) ∨ ∃ n : ℕ, (perm i : E → E)^[n] f = e
  cross {i j} : i ≠ j → Injective (fun e => (row i e,row j e))
  ordered (i e) : stamp i (site e) < stamp i (site (perm i e))
  increment (i e) : site (perm i e) = site e+C.delta i (shift (site e) x)
  up (i e) : shift (site (perm i e)) x = C.T i (shift (site e) x)
  down (i e) : shift (site ((perm i).symm e)) x = C.S i (shift (site e) x)

namespace Frame
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {C : Chain Ω (Fin 4) μ}
variable {shift : Rank → Ω → Ω} {x : Ω} {E : Type*} {Row : Fin 4 → Type*} (M : Frame C shift x E Row)

def track (i : Fin 4) (e : E) (t : ℤ) : E := iter (M.perm i) (M.perm i).symm t e

def name (e : E) (i : Fin 4) : Sigma Row := ⟨i,M.row i e⟩

def root (e : E) := shift (M.site e) x

def base (l : Sigma Row) : E := (M.surj l.1 l.2).choose

lemma base_row (l : Sigma Row) : M.row l.1 (M.base l) = l.2 := (M.surj l.1 l.2).choose_spec

lemma same_track (i e f) : M.row i e = M.row i f ↔ ∃ t, M.track i e t = f := by
  rw [M.same]; constructor
  · rintro (⟨n,hn⟩|⟨n,hn⟩)
    · exact ⟨(n:ℤ),hn⟩
    · refine ⟨-(n:ℤ),?_⟩; rw [track,iter_neg_nat,←hn]; exact (M.perm i).left_inv.iterate n f
  · rintro ⟨t,ht⟩
    cases t with
    | ofNat n => exact Or.inl ⟨n, ht⟩
    | negSucc n => refine Or.inr ⟨n+1,?_⟩; rw [←ht]; exact (M.perm i).right_inv.iterate (n+1) e

lemma root_track (i : Fin 4) (e : E) (t : ℤ) : M.root (M.track i e t) = iter (C.T i) (C.S i) t (M.root e) := by
  cases t with
  | ofNat n => exact (show Semiconj M.root (M.perm i) (C.T i) from M.up i).iterate_right n e
  | negSucc n => exact (show Semiconj M.root (M.perm i).symm (C.S i) from M.down i).iterate_right (n+1) e

lemma coord_track (i : Fin 4) (e : E) (t : ℤ) : C.path i t (M.root e) = M.site (M.track i e t)-M.site e := by
  have pos (n : ℕ) (e : E) : birkhoffSum (C.T i) (C.delta i) n (M.root e) = M.site ((M.perm i : E→E)^[n] e)-M.site e := by
    induction n generalizing e with
    | zero => simp
    | succ n ih =>
      rw [birkhoffSum_succ',←show M.root (M.perm i e) = C.T i (M.root e) from M.up i e,ih,Function.iterate_succ_apply]
      have h := M.increment i e; change M.site (M.perm i e) = M.site e + C.delta i (M.root e) at h
      rw [h]; abel
  have neg (n : ℕ) (e : E) : birkhoffSum (C.S i) (C.delta i) n (M.root ((M.perm i).symm e)) =
      M.site e-M.site ((⇑(M.perm i).symm)^[n] e) := by
    induction n generalizing e with
    | zero => simp
    | succ n ih =>
      rw [birkhoffSum_succ',←show M.root ((M.perm i).symm ((M.perm i).symm e)) = C.S i (M.root ((M.perm i).symm e)) from M.down i _,ih,Function.iterate_succ_apply]
      have h := M.increment i ((M.perm i).symm e); rw [Equiv.apply_symm_apply] at h
      change M.site e = M.site ((M.perm i).symm e) + C.delta i (M.root ((M.perm i).symm e)) at h
      rw [h]; abel
  cases t with
  | ofNat n => exact pos n e
  | negSucc n =>
    change -birkhoffSum (C.S i) (C.delta i) (n+1) (C.S i (M.root e)) = _
    rw [←show M.root ((M.perm i).symm e) = C.S i (M.root e) from M.down i e,neg,neg_sub]; rfl

lemma mono_stamp (i : Fin 4) (e : E) : StrictMono (fun t => stamp i (M.site (M.track i e t))) := by
  apply strictMono_int_of_lt_succ; intro t
  have hs : M.track i e (t+1) = M.perm i (M.track i e t) := by
    simp only [track,perm_signed,add_comm t (1:ℤ),zpow_add,zpow_one,Equiv.Perm.mul_apply]
  simp only [hs]; exact M.ordered ..

lemma site_spread (i : Fin 4) (e : E) (t : ℤ) : |(t:ℝ)| ≤ ‖lattice (M.site (M.track i e t))-lattice (M.site e)‖ := by
  have ht := abs_transport (M.mono_stamp i e) t
  change |t| ≤ |stamp i (M.site (M.track i e t))-stamp i (M.site e)| at ht
  exact le_trans (by exact_mod_cast ht) (abs_stamp i _ _)

/-- Any measurable unary invariant of the forward reanchor evaluated on an
actual row is a function only of its orbit label. -/
lemma unary {B : Type*} (v : Fin 4 → Ω → B) (hv : ∀ i ω, v i (C.T i ω) = v i ω) (i : Fin 4) (e f : E)
    (h : M.row i e=M.row i f) : v i (M.root e) = v i (M.root f) := by
  have step : (v i ∘ M.root) ∘ (M.perm i : E→E) = v i ∘ M.root := by
    funext a; change v i (M.root (M.perm i a)) = _; rw [show M.root (M.perm i a) = _ from M.up i a,hv]; rfl
  rcases (M.same i e f).mp h with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · exact (congrFun (iterate_invariant step n) e).symm
  · exact congrFun (iterate_invariant step n) f

def disk (R : ℝ) : Finset E :=
  let s := {e | ‖lattice (M.site e)‖ ≤ R}
  let b : (M.site ⁻¹' (tile ⌈R⌉₊ : Set Rank)).Finite := (tile ⌈R⌉₊).finite_toSet.preimage M.inj.injOn
  (b.subset (t:=s) fun _ he => lattice_mem_tile (he.trans (Nat.le_ceil R))).toFinset

lemma mem_disk (R : ℝ) (e : E) : e ∈ M.disk R ↔ ‖lattice (M.site e)‖ ≤ R := Set.Finite.mem_toFinset _

def names (e : E) : Finset (Sigma Row) := Finset.univ.image (M.name e)

lemma name_mem (e : E) (l : Sigma Row) : l ∈ M.names e ↔ l.2=M.row l.1 e := by
  constructor
  · intro h; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; rfl
  · intro h; refine Finset.mem_image.mpr ⟨l.1,Finset.mem_univ _,?_⟩; obtain ⟨i,b⟩ := l; dsimp only at h; rw [h]; rfl

def web : Web (Sigma Row) E where
  pos e := lattice (M.site e)
  inside := M.disk
  mem_inside e R := M.mem_disk R e
  rows := M.names
  card_rows e := (Finset.card_image_of_injective _ (fun i j h => congrArg Sigma.fst h)).trans (by simp)
  drift l := C.velocity l.1 (M.root (M.base l))
  clock l e := M.track l.1 e
  clock_mem {l e} h k := (M.name_mem _ _).mpr (((M.name_mem ..).mp h).trans ((M.same_track ..).mpr ⟨k,rfl⟩))
  clock_inj {l e} _ := fun i j h => (M.mono_stamp l.1 e).injective (congrArg (fun a => stamp l.1 (M.site a)) h)
  clock_surj {l e f} he hf := (M.same_track ..).mp (((M.name_mem ..).mp he).symm.trans ((M.name_mem ..).mp hf))
  clock_spread {l e} _ := M.site_spread l.1 e
  active l := ⟨M.base l,(M.name_mem ..).mpr (M.base_row l).symm⟩

lemma pair : PairLinear (fun l e => l ∈ M.web.rows e) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ e f hn ha hb hc hd
  replace ha := (M.name_mem ..).mp ha; replace hb := (M.name_mem ..).mp hb; replace hc := (M.name_mem ..).mp hc; replace hd := (M.name_mem ..).mp hd
  have hij : i≠j := by rintro rfl; apply hn; exact congrArg (Sigma.mk i) (ha.trans hb.symm)
  exact M.cross hij (Prod.ext (ha.symm.trans hc) (hb.symm.trans hd))

/-- Measurable keep predicate pulled back to this sample's fixed events. -/
def mask (K : Set Ω) : Set E := M.root ⁻¹' K

def rowRate (K : Set Ω) (l : Sigma Row) : ℝ := C.rate K l.1 (M.root (M.base l))

lemma rate_repr (K : Set Ω) (e : E) (l : Sigma Row) (hl : l ∈ M.web.rows e) :
    C.rate K l.1 (M.root e) = M.rowRate K l :=
  M.unary (C.rate K) (C.rate_shift K) _ _ _ (((M.base_row l).trans ((M.name_mem ..).mp hl)).symm)

lemma drift_repr (e : E) (l : Sigma Row) (hl : l ∈ M.web.rows e) :
    C.velocity l.1 (M.root e) = M.web.drift l :=
  M.unary C.velocity C.velocity_shift _ _ _ (((M.base_row l).trans ((M.name_mem ..).mp hl)).symm)

lemma ticks (K : Set Ω) (e : E) (l : Sigma Row) : M.web.ticks (M.mask K) l e =
    {t | iter (C.T l.1) (C.S l.1) t (M.root e) ∈ K} := by
  ext t; change M.root (M.track l.1 e t) ∈ K ↔ _; rw [M.root_track]; rfl

/-- Positive-rate restriction of the actual raw web. -/
def kept {K : Set Ω} (hK : MeasurableSet K)
    (H : ∀ z, (C.probe hK).Approx (shift z x)) : M.web.Keep (M.mask K) where
  root _ := rfl
  rate := M.rowRate K
  positive {l} hl := by
    obtain ⟨e,he,hl⟩ := hl; rw [←M.rate_repr K e l hl]; exact (H (M.site e) he l.1).1
  freq {l e} he hl := by
    rw [M.ticks,← M.rate_repr K e l hl]; exact (H (M.site e) he l.1).2.1

/-- This is the required `Probe.Realizes`, *deduced* from one-step rank
pointer geometry and the exact f286 row orbit characterization. -/
def realizes {K : Set Ω} (hK : MeasurableSet K) (H : ∀ z, (C.probe hK).Approx (shift z x)) :
    (C.probe hK).Realizes (M.kept hK H) shift x where
  site := M.site
  injective := M.inj
  pos _ := rfl
  slot := M.name
  labels _ _ := (Finset.mem_image.trans (by simp))
  keep _ := Iff.rfl
  walk e i t := M.root_track i e t
  disp e i t := by change lattice (C.path i t (M.root e)) = _; rw [M.coord_track,lattice_sub]; rfl
  drift e i := M.drift_repr e (M.name e i) ((M.name_mem ..).mpr rfl)
  rate e i := M.rate_repr K e (M.name e i) ((M.name_mem ..).mpr rfl)

lemma speed_lower {K : Set Ω} {hK : MeasurableSet K} (H : ∀ z, (C.probe hK).Approx (shift z x))
    (e : E) (he : e ∈ M.mask K) (i : Fin 4) : 1 ≤ ‖C.velocity i (M.root e)‖ := by
  by_contra! hv
  let u := ‖C.velocity i (M.root e)‖
  obtain ⟨B,hB⟩ := (H (M.site e) he i).2.2 ((1-u)/2) (by dsimp [u]; linarith)
  obtain ⟨m,hm⟩ : ∃ m : ℕ, 2*B/(1-u) < (m:ℝ) := exists_nat_gt _
  have hm' := (div_lt_iff₀ (by dsimp [u]; linarith : 0 < 1-u)).mp hm
  have ha := hB (m:ℤ); change ‖lattice (C.path i (m:ℤ) (M.root e))-(m:ℤ)*C.velocity i (M.root e)‖ ≤ _ at ha
  have sp := M.site_spread i e (m:ℤ); rw [←lattice_sub,←M.coord_track] at sp
  have hb := norm_add_le (lattice (C.path i (m:ℤ) (M.root e))-(m:ℤ)*C.velocity i (M.root e)) ((m:ℤ)*C.velocity i (M.root e))
  rw [sub_add_cancel,norm_mul,Complex.norm_intCast] at hb
  simp only [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m)] at ha sp hb
  change _ ≤ _ + (m:ℝ)*u at hb
  nlinarith only [hb,sp,hm',ha]

lemma rate_upper {K : Set Ω} {hK : MeasurableSet K} (H : ∀ z, (C.probe hK).Approx (shift z x))
    (e : E) (he : e ∈ M.mask K) (i : Fin 4) : C.rate K i (M.root e) ≤ 1 := by
  by_contra! hr
  let q := C.rate K i (M.root e)
  obtain ⟨B,hB⟩ := (H (M.site e) he i).2.1 ((q-1)/2) (by dsimp [q]; linarith)
  obtain ⟨m,hm⟩ : ∃ m : ℕ, 2*B/(q-1) < (m:ℝ) := exists_nat_gt _
  have hm' := (div_lt_iff₀ (by dsimp [q]; linarith : 0 < q-1)).mp hm
  let V := {s | (C.probe hK).hit i s (shift (M.site e) x)}
  have ha := hB (m:ℤ); change |(count V (m:ℤ):ℝ)-q*((m:ℤ):ℝ)| ≤ _ at ha
  have hb : (count V (m:ℤ):ℝ) ≤ m := by
    have h := (Finset.Ico (0:ℤ) (m:ℤ)).card_filter_le (·∈V); simp only [Int.card_Ico,sub_zero,Int.toNat_natCast] at h
    exact_mod_cast (show count V (m:ℤ) ≤ (m:ℤ) by unfold count; omega)
  simp only [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m)] at ha
  nlinarith only [(abs_le.mp ha).1,hb,hm']

/-- The local angular/speed and retained-rate cuts are tested at the REAL
label of every retained event; no artificial bounds needed on unused rows. -/
def params {K : Set Ω} (hK : MeasurableSet K) (H : ∀ z, (C.probe hK).Approx (shift z x))
    {θ U ρ : ℝ} (hθ : 0 < θ) (hU : 1 ≤ U) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (bounds : ∀ e ∈ M.mask K, ∀ i, ρ ≤ C.rate K i (M.root e) ∧ ‖C.velocity i (M.root e)‖ ≤ U)
    (angles : ∀ e ∈ M.mask K, ∀ i j, i ≠ j → θ*‖C.velocity i (M.root e)‖^2*‖C.velocity j (M.root e)‖^2 ≤ wedge (C.velocity i (M.root e)) (C.velocity j (M.root e))^2) :
    (M.kept hK H).web.Params := by
  apply (M.kept hK H).params hθ hU hρ hρ' _ _
  · rintro l ⟨e,he,hl⟩; obtain ⟨hr,hu⟩ := bounds e he l.1
    change ρ ≤ M.rowRate K l ∧ M.rowRate K l ≤ 1 ∧ 1 ≤ ‖M.web.drift l‖ ∧ ‖M.web.drift l‖ ≤ U
    rw [←M.rate_repr K e l hl,←M.drift_repr e l hl]
    exact ⟨hr,M.rate_upper H e he _, M.speed_lower H e he _,hu⟩
  · intro e he l hl b hb hd; rw [←M.drift_repr e l hl,←M.drift_repr e b hb]
    apply angles e he _ _; rintro hc; apply hd
    obtain ⟨i,l⟩ := l; obtain ⟨j,b⟩ := b; change i=j at hc; subst j
    exact congrArg (Sigma.mk _) (((M.name_mem ..).mp hl).trans ((M.name_mem ..).mp hb).symm)

/-- Each such nondegenerate retained fixed-world probe supplies finite
annular reconstruction. Applications can still use the returned tails for
witness bounds rather than just the seed. -/
theorem seeded {K : Set Ω} {hK : MeasurableSet K}
    (H : ∀ z, (C.probe hK).Approx (shift z x)) (P : (M.kept hK H).web.Params)
    (U : ∀ ε : ℝ, 0 < ε → (C.probe hK).Profile shift x ε) :
    (M.kept hK H).web.Tails P.ε ∧ Nonempty (Telescope (fun l e => l ∈ (M.kept hK H).web.rows e)) := by
  have h := (M.realizes hK H).kept_tails P.εpos (U _ P.εpos)
  exact ⟨h,(M.kept hK H).web.has_telescope P h⟩

end Frame
end
end Erdos101.Seed.Ordinal
