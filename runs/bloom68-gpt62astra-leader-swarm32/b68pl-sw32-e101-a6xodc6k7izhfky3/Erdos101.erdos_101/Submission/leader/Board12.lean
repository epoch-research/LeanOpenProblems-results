import Submission.SourceClock12

/-! Local realizability of concrete toroidal rank signatures. The only
nonperiodic feature is the SIGNED ordering of clocks, resolved either on a
bounded interior test patch or by leaving enough vacant padding globally.
No stationarity or cap condition is passed by bare weak convergence. -/
namespace Erdos101.Board12
open ShearedWeb12 RankRows12
abbrev Rank := ℤ × ℤ
abbrev Torus (n : ℕ) := ZMod (n+1) × ZMod (n+1)
def wrap (n : ℕ) (x : Rank) : Torus n := (x.1,x.2)
@[simp] lemma wrap_sub (n) (x y : Rank) : wrap n (x-y) = wrap n x-wrap n y := by ext <;> simp [wrap]
@[simp] lemma wrap_add (n) (x y : Rank) : wrap n (x+y) = wrap n x+wrap n y := by ext <;> simp [wrap]

def repr (n : ℕ) (p : Torus n) : Rank := ((p.1.val : ℕ),(p.2.val : ℕ))
@[simp] lemma wrap_repr (n) (p : Torus n) : wrap n (repr n p) = p := by ext <;> simp [wrap,repr]

/-- Both ordinal coordinates are ranks of subsets of the actual input. -/
theorem pos_bounds (W : Web) (e : W.M) : W.pos e ∈ Set.Icc (0 : Rank) ((W.S.card : ℤ),(W.S.card : ℤ)) := by
  have h i : Web.rnk (W.part i) e ≤ W.S.card := (Finset.card_filter_le _ _).trans (Finset.card_le_card (W.sub i))
  refine ⟨⟨Int.natCast_nonneg _,Int.natCast_nonneg _⟩,⟨?_,?_⟩⟩
  · exact Int.ofNat_le.mpr (h 0)
  · exact Int.ofNat_le.mpr (h 2)

private theorem int_lift {n : ℕ} {a b : ℤ} (h : (a : ZMod (n+1)) = b) (hab : |b-a|<(n:ℤ)+1) : a=b := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b (n+1)).mp h
  have ha : |b-a| < ((n+1:ℕ):ℤ) := by exact_mod_cast hab
  exact (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd ha)).symm

/-- Local coordinate lift criterion. `Window` measures the query stencil,
not the row chain traced by links in the decoded infinite array. -/
def Window (A : Finset Rank) (s : ℕ) : Prop := ∀ x ∈ A, ∀ y ∈ A,
  |x.1-y.1| ≤ (s:ℤ) ∧ |x.2-y.2| ≤ (s:ℤ)

def Location (W : Web) (n : ℕ) (r : Torus n) (x : Rank) (e : W.M) : Prop :=
  wrap n (W.pos e) = r+wrap n x

def Lifted (W : Web) (n : ℕ) (r : Torus n) (A : Finset Rank) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ e f : W.M, Location W n r x e → Location W n r y f → W.pos f-W.pos e=y-x

theorem addr_injective (W : Web) {n : ℕ} (hn : W.S.card ≤ n) : Function.Injective (wrap n ∘ W.pos) := by
  intro e f eq; apply W.pos_injective
  have he := pos_bounds W e; have hf := pos_bounds W f
  have h {a b : ℤ} (he₀ : 0≤a) (he₁ : a≤W.S.card) (hf₀ : 0≤b) (hf₁ : b≤W.S.card)
      (hab : (a : ZMod (n+1)) =b) : a=b :=
    int_lift hab (abs_lt.mpr ⟨by omega,by omega⟩)
  exact Prod.ext (h he.1.1 he.2.1 hf.1.1 hf.2.1 (congrArg Prod.fst eq))
    (h he.1.2 he.2.2 hf.1.2 hf.2.2 (congrArg Prod.snd eq))

/-- In the padded torus, all active sites in ANY small translated query
stencil are in the same real copy. This holds for every torus root. -/
theorem lifted_padded (W : Web) {n s : ℕ} (hn : W.S.card+s ≤ n) (r : Torus n) {A : Finset Rank}
    (hs : Window A s) : Lifted W n r A := by
  intro x hx y hy e f he hf
  have ea := pos_bounds W e; have fa := pos_bounds W f; have hh := hs y hy x hx
  have hw : wrap n (W.pos f - W.pos e) = wrap n (y-x) := by
    rw [wrap_sub,wrap_sub, he, hf]; abel
  have h {u v a : ℤ} (heu : 0≤u) (hfu : u≤W.S.card) (hev : 0≤v) (hfv : v≤W.S.card)
      (ha : |a| ≤ (s : ℤ)) (heq : ((v-u:ℤ):ZMod (n+1))=a) : v-u=a := by
    obtain ⟨ha0,ha1⟩ := abs_le.mp ha
    apply int_lift heq; rw [abs_lt]; omega
  exact Prod.ext (h ea.1.1 ea.2.1 fa.1.1 fa.2.1 hh.1 (congrArg Prod.fst hw))
    (h ea.1.2 ea.2.2 fa.1.2 fa.2.2 hh.2 (congrArg Prod.snd hw))

/-- Without padding, a normal collar test suffices. Its hypothesis has the
same form as checking `[0,n]^2` for the root+query coordinates, and nothing
is imposed on unoccupied sites' geometry or off-patch successors. -/
theorem lifted_interior (W : Web) {n : ℕ} (hn : W.S.card ≤ n) (r : Torus n) {A : Finset Rank}
    (hA : ∀ x ∈ A, repr n r+x ∈ Set.Icc (0 : Rank) ((n:ℤ),(n:ℤ))) : Lifted W n r A := by
  have lift (x) (hx : x ∈ A) (e : W.M) (loc : Location W n r x e) : W.pos e = repr n r+x := by
    have u := pos_bounds W e; have v := hA x hx
    have q : wrap n (W.pos e) = wrap n (repr n r+x) := by simpa [Location] using loc
    have h {a b : ℤ} (a0 : 0≤a) (a1 : a≤W.S.card) (b0 : 0≤b) (b1 : b≤n)
        (ab : (a : ZMod (n+1))=b) : a=b := int_lift ab (abs_lt.mpr ⟨by omega,by omega⟩)
    exact Prod.ext (h u.1.1 u.2.1 v.1.1 v.2.1 (congrArg Prod.fst q))
      (h u.1.2 u.2.2 v.1.2 v.2.2 (congrArg Prod.snd q))
  intro x hx y hy e f he hf
  rw [lift x hx e he,lift y hy f hf]; abel

theorem window_exists (A : Finset Rank) : ∃ s, Window A s := by
  let d (x : Rank) := x.1.natAbs+x.2.natAbs
  refine ⟨2*A.sup d,?_⟩
  intro x hx y hy
  have h (x : Rank) (h : x ∈ A) : |x.1|≤(A.sup d : ℕ) ∧ |x.2|≤(A.sup d:ℕ) := by
    have w : d x ≤ A.sup d := Finset.le_sup h
    change x.1.natAbs + x.2.natAbs ≤ A.sup d at w
    simp only [←Int.natCast_natAbs]
    omega
  obtain ⟨x1,x2⟩ := h x hx; obtain ⟨y1,y2⟩ := h y hy
  have h1 := abs_sub x.1 y.1; have h2 := abs_sub x.2 y.2
  constructor <;> omega
/-- Reading a finite code on a translated test patch: active bits are
membership in the physical diagram, row bits compare sites (BOTH coordinates),
and each asserted pointer has its actual geometrically adjacent target. -/
structure Reads (W : Web) (n : ℕ) (r : Torus n) (A : Finset Rank) (c : Codes.Code (Fin 4) Rank) : Prop where
  active : ∀ x ∈ A, Codes.hot c x ↔ ∃ e : W.M, Location W n r x e
  row : ∀ i, ∀ x ∈ A, ∀ y ∈ A, ∀ e f : W.M, Location W n r x e → Location W n r y f →
    (Codes.hit c 0 i x y ↔ W.label i e = W.label i f)
  next : ∀ i, ∀ x ∈ A, ∀ y ∈ A, ∀ e : W.M, Location W n r x e → Codes.hit c 1 i x y →
    ∃ f : W.M, Location W n r y f ∧ W.Immediate i e f
  prev : ∀ i, ∀ x ∈ A, ∀ y ∈ A, ∀ e : W.M, Location W n r x e → Codes.hit c 2 i x y →
    ∃ f : W.M, Location W n r y f ∧ W.Immediate i f e

theorem move_loc {W : Web} {n : ℕ} {r : Torus n} {x y : Rank} {e f : W.M}
    (he : Location W n r x e) (d : W.pos f-W.pos e=y-x) : Location W n r y f := by
  unfold Location at he ⊢
  have h := congrArg (wrap n) d; simp only [wrap_sub,he] at h
  rw [sub_eq_iff_eq_add.mp h]; abel

private lemma time_sub (i : Fin 4) (z w : Rank) : Web.time i (z-w)=Web.time i z -Web.time i w := by
  by_cases h:i=0 <;> simp [Web.time,h]; omega

/-- Exact finite realizability on any lifted test stencil for the f286
`Codes.Feasible` closed predicate, using the real input `W.src` itself. -/
theorem feasible {W : Web} {n : ℕ} {r : Torus n} {A : Finset Rank} {c : Codes.Code (Fin 4) Rank}
    (q : Reads W n r A c) (lift : Lifted W n r A) : Codes.Feasible Web.time c P P A := by
  classical
  let pick (x : A) (h : Codes.hot c x) : W.M := ((q.active x x.2).mp h).choose
  have loc (x : A) (h : Codes.hot c x) : Location W n r x (pick x h) := ((q.active x x.2).mp h).choose_spec
  have unq (x : A) (h : Codes.hot c x) (f : W.M) (hf : Location W n r x f) : pick x h=f := by
    have eq := lift x x.2 x x.2 (pick x h) f (loc x h) hf
    apply W.pos_injective
    simp only [sub_self,sub_eq_zero] at eq
    exact eq.symm
  let val (x : A) : P := if h:Codes.hot c x then (pick x h).val else (0,0)
  have valP (x : A) (h : Codes.hot c x) : val x = (pick x h).val := dif_pos h
  refine ⟨W.src,val,?_⟩
  constructor
  · intro x hx y hy h
    change Codes.hot c x at hx; change Codes.hot c y at hy
    rw [valP x hx,valP y hy] at h
    have he : pick x hx=pick y hy := Subtype.ext h
    have hz := lift x x.2 y y.2 (pick x hx) (pick y hy) (loc x hx) (loc y hy)
    rw [he,sub_self,eq_comm,sub_eq_zero] at hz
    exact Subtype.ext hz.symm
  · intro x hx; change Codes.hot c x at hx; rw [valP x hx]; exact (pick x hx).2
  · intro i x y hx hy; change Codes.hot c x at hx; change Codes.hot c y at hy
    rw [valP x hx,valP y hy,W.src_row,W.src_row]
    exact q.row i x x.2 y y.2 _ _ (loc x hx) (loc y hy)
  · intro i x y hx hy; change Codes.hot c x at hx; change Codes.hot c y at hy
    rw [valP x hx,valP y hy,W.src_time,W.src_time]
    have hh := congrArg (Web.time i) (lift x x.2 y y.2 (pick x hx) (pick y hy) (loc x hx) (loc y hy))
    rw [time_sub,time_sub] at hh; omega
  · intro i x y hx h
    change Codes.hot c x at hx
    obtain ⟨f,hf,step⟩ := q.next i x x.2 y y.2 _ (loc x hx) h
    have hy := (q.active y y.2).mpr ⟨f,hf⟩
    refine ⟨hy,?_⟩; rw [valP x hx,valP y hy,unq y hy f hf]; exact (W.src_step i _ _).mpr step
  · intro i x y hx h
    change Codes.hot c x at hx
    obtain ⟨f,hf,step⟩ := q.prev i x x.2 y y.2 _ (loc x hx) h
    have hy := (q.active y y.2).mpr ⟨f,hf⟩
    refine ⟨hy,?_⟩; rw [valP x hx,valP y hy,unq y hy f hf]; exact (W.src_step i _ _).mpr step
/- The following structural type is definitionally the `RankLaw27.World` of
f322. This avoids any need for the source adapter to depend on the measure
construction; projecting finite tests commutes definitionally with its API. -/
abbrev World (A D K : Type*) := Rank →
  (A × Fin 2 × (D → Fin 2 × ENNReal × (Rank → Fin 2))) × (MvPolynomial (Rank × K) ℚ → Fin 3)

noncomputable def diff {K : Type*} (k : K) (x y : Rank) : MvPolynomial (Rank × K) ℚ :=
  MvPolynomial.X (x,k) - MvPolynomial.X (y,k)

/-- Continuous finite-test projection of the rich signed world onto the
rank row alphabet. Equality of BOTH raw coordinates, not just the slope,
determines same-ID for the finite real sites in a given slot. -/
noncomputable def rowCode {A D K : Type*} (ax : Fin 4 → Fin 2 → K) (go back : Fin 4 → D) (ω : World A D K) : Codes.Code (Fin 4) Rank
  | .inl x => decide ((ω x).1.2.1 = 1)
  | .inr (j,i,x,y) => if j=0 then decide ((ω 0).2 (diff (ax i 0) x y)=0 ∧ (ω 0).2 (diff (ax i 1) x y)=0)
      else if j=1 then decide ((((ω x).1.2.2 (go i)).2.2 (y-x))=1)
      else decide ((((ω x).1.2.2 (back i)).2.2 (y-x))=1)

theorem rowCode_cont {A D K : Type*} [TopologicalSpace A] (ax : Fin 4 → Fin 2 → K) (go back : Fin 4 → D) :
    Continuous (rowCode (A:=A) ax go back) := by
  have bit : Continuous (fun a : Fin 2 => decide (a=1)) := continuous_of_discreteTopology
  have eqpair : Continuous (fun a : Fin 3 × Fin 3 => decide (a.1=0 ∧ a.2=0)) := continuous_of_discreteTopology
  apply continuous_pi
  rintro (x|⟨j,i,x,y⟩)
  · apply bit.comp
    exact continuous_fst.comp (continuous_snd.comp (continuous_fst.comp (continuous_apply x)))
  · by_cases h : j=0
    · simpa [rowCode,h,Function.comp_def] using eqpair.comp (f:=fun ω : World A D K =>
        ((ω 0).2 (diff (ax i 0) x y),(ω 0).2 (diff (ax i 1) x y))) (by fun_prop)
    · by_cases w:j=1
      · simpa [rowCode,h,w,Function.comp_def] using bit.comp (f:=fun ω : World A D K =>
          ((ω x).1.2.2 (go i)).2.2 (y-x)) (by fun_prop)
      · simpa [rowCode,h,w,Function.comp_def] using bit.comp (f:=fun ω : World A D K =>
          ((ω x).1.2.2 (back i)).2.2 (y-x)) (by fun_prop)

/-- API for an actual rich array state. No conditions on ID or raw values
at an empty site, and no requirement that the relative-position query y−x
remain in the original box unless both endpoints are occupied. -/
theorem reads_states {A D K : Type*} (ax : Fin 4 → Fin 2 → K) (go back : Fin 4 → D) (ω : World A D K)
    (W : Web) (n : ℕ) (r : Torus n) (S : Finset Rank)
    (active : ∀ x ∈ S, (ω x).1.2.1=1 ↔ ∃ e : W.M, Location W n r x e)
    (raw : ∀ i, ∀ x ∈ S, ∀ y ∈ S, ∀ e f : W.M, Location W n r x e → Location W n r y f →
      ((ω 0).2 (diff (ax i 0) x y)=0 ↔ (W.label i e).1=(W.label i f).1) ∧
      ((ω 0).2 (diff (ax i 1) x y)=0 ↔ (W.label i e).2=(W.label i f).2))
    (forward : ∀ i, ∀ x ∈ S, ∀ y ∈ S, ∀ e : W.M, Location W n r x e →
      ((ω x).1.2.2 (go i)).2.2 (y-x)=1 → ∃ f : W.M, W.pos f-W.pos e=y-x ∧ W.Immediate i e f)
    (backward : ∀ i, ∀ x ∈ S, ∀ y ∈ S, ∀ e : W.M, Location W n r x e →
      ((ω x).1.2.2 (back i)).2.2 (y-x)=1 → ∃ f : W.M, W.pos f-W.pos e=y-x ∧ W.Immediate i f e) :
    Reads W n r S (rowCode ax go back ω) := by
  constructor
  · intro x hx; simpa [Codes.hot,rowCode] using active x hx
  · intro i x hx y hy e f he hf
    obtain ⟨x0,x1⟩ := raw i x hx y hy e f he hf
    simp [Codes.hit,rowCode,x0,x1,Prod.ext_iff]
  · intro i x hx y hy e he hh
    have h : ((ω x).1.2.2 (go i)).2.2 (y-x)=1 := by simpa [Codes.hit,rowCode] using hh
    obtain ⟨f,hf,hg⟩ := forward i x hx y hy e he h
    exact ⟨f,move_loc he hf,hg⟩
  · intro i x hx y hy e he hh
    have h : ((ω x).1.2.2 (back i)).2.2 (y-x)=1 := by simpa [Codes.hit,rowCode] using hh
    obtain ⟨f,hf,hg⟩ := backward i x hx y hy e he h
    exact ⟨f,move_loc he hf,hg⟩
/-- Apply the all-safe-closed-tests property (`RankLaw27.safe_laws`) directly
on the rich law. No separate selection of a projected-law subsequence, field,
or independently chosen row-ID labeling is allowed or needed. -/
theorem legal_padded {A D K : Type*} [TopologicalSpace A] (ax : Fin 4 → Fin 2 → K) (go back : Fin 4 → D)
    (W : ℕ → Web) (n : ℕ → ℕ) (st : ∀ j, Torus (n j) → World A D K)
    (pad : ∀ s : ℕ, ∃ N, ∀ j ≥ N, (W j).S.card+s ≤ n j)
    (read : ∀ j r S, Reads (W j) (n j) r S (rowCode ax go back (st j r))) (ω : World A D K)
    (transfer : ∀ F : Set (World A D K), IsClosed F →
      (∃ N, ∀ j ≥ N, ∀ r, st j r ∈ F) → ω ∈ F) :
    Codes.Legal Web.time (rowCode ax go back ω) P P := by
  intro S _
  apply transfer {u | Codes.Feasible Web.time (rowCode ax go back u) P P S}
  · exact (Codes.isClopen_feasible Web.time P P S).isClosed.preimage (rowCode_cont _ _ _)
  obtain ⟨s,hs⟩ := window_exists S
  obtain ⟨N,hN⟩ := pad s
  exact ⟨N,fun j hj r => feasible (read j r S) (lifted_padded _ (hN j hj) r hs)⟩

/-- Unpadded/collared variant; any actual collar predicate is usable via
its defining rank-coordinate inequalities. -/
theorem legal_inside {A D K : Type*} [TopologicalSpace A] (ax : Fin 4 → Fin 2 → K) (go back : Fin 4 → D)
    (W : ℕ → Web) (n : ℕ → ℕ) (hn : ∀ j, (W j).S.card ≤ n j) (st : ∀ j, Torus (n j) → World A D K)
    (inner : ℕ → (j:ℕ) → Torus (n j) → Prop)
    (cert : ∀ S : Finset Rank, ∃ s N : ℕ, ∀ j ≥ N, ∀ r, inner s j r → ∀ x ∈ S,
      repr (n j) r+x ∈ Set.Icc (0:Rank) ((n j:ℤ),(n j:ℤ)))
    (read : ∀ j r S, Reads (W j) (n j) r S (rowCode ax go back (st j r))) (ω : World A D K)
    (transfer : ∀ F : Set (World A D K), IsClosed F →
      (∃ s N, ∀ j ≥ N, ∀ r, inner s j r → st j r ∈ F) → ω ∈ F) :
    Codes.Legal Web.time (rowCode ax go back ω) P P := by
  intro S _
  apply transfer {u | Codes.Feasible Web.time (rowCode ax go back u) P P S}
  · exact (Codes.isClopen_feasible Web.time P P S).isClosed.preimage (rowCode_cont _ _ _)
  obtain ⟨s,N,h⟩ := cert S
  exact ⟨s,N,fun j hj r hr => feasible (read j r S) (lifted_interior _ (hn j) r (h j hj r hr))⟩
/- Bind the two remaining concrete hypotheses of `legal_inside` and
`Codes.coherent_decode`: geometry of the collar and finiteness of pointers. -/
theorem collar_cert (n : ℕ → ℕ) (S : Finset Rank) : ∃ s : ℕ, ∀ j (r : Torus (n j)),
    ¬(r.1.val<s ∨ n j-r.1.val<s ∨ r.2.val<s ∨ n j-r.2.val<s) →
      ∀ x ∈ S, repr (n j) r+x ∈ Set.Icc (0:Rank) ((n j:ℤ),(n j:ℤ)) := by
  let d (x:Rank) := x.1.natAbs+x.2.natAbs
  let s := S.sup d
  refine ⟨s,?_⟩
  intro j r h x hx
  push Not at h
  have h1 : r.1.val ≤ n j := by have := ZMod.val_lt r.1; omega
  have h2 : r.2.val ≤ n j := by have := ZMod.val_lt r.2; omega
  have hd : x.1.natAbs+x.2.natAbs ≤ s := Finset.le_sup (f:=d) hx
  have ha : |x.1| ≤ (s:ℤ) ∧ |x.2| ≤ (s:ℤ) := by simp only [←Int.natCast_natAbs]; omega
  obtain ⟨a,b⟩ := abs_le.mp ha.1; obtain ⟨d,e⟩ := abs_le.mp ha.2
  change ((0 : ℤ) ≤ r.1.val+x.1 ∧ (0:ℤ)≤r.2.val+x.2) ∧ (r.1.val+x.1 ≤ n j ∧ r.2.val+x.2 ≤ n j)
  omega

theorem covered_of_ptr {A D K : Type*} (ax : Fin 4 → Fin 2 → K) (go back : Fin 4 → D) (ω : World A D K)
    (hp : ∀ (x : Rank) (d : D), (ω x).1.2.1=1 → ∃ v, ((ω x).1.2.2 d).2.2 v=1) :
    Codes.Covered (rowCode ax go back ω) := by
  intro i x hx
  have hh : (ω x).1.2.1=1 := by simpa [rowCode,Codes.hot] using hx
  obtain ⟨v,hv⟩ := hp x (go i) hh
  obtain ⟨w,hw⟩ := hp x (back i) hh
  exact ⟨⟨x+v,by simpa [rowCode,Codes.hit] using hv⟩,⟨x+w,by simpa [rowCode,Codes.hit] using hw⟩⟩

/-- Row reconstruction recovers the actual two decoded integer-offset
functions simultaneously, not merely abstractly isomorphic permutations. -/
theorem decoded_go {A D K : Type*} (ax : Fin 4 → Fin 2 → K) (go back : Fin 4 → D) (ω : World A D K)
    (h : Codes.Legal Web.time (rowCode ax go back ω) P P) (b : Codes.Covered (rowCode ax go back ω))
    (i : Fin 4) (x : {a // Codes.hot (rowCode ax go back ω) a}) (u v : Rank)
    (hu : ((ω x).1.2.2 (go i)).2.2 u=1) (hv : ((ω x).1.2.2 (back i)).2.2 v=1) :
    ((Codes.decode h b).next i x).val=x.val+u ∧ ((Codes.decode h b).prev i x).val=x.val+v :=
  ⟨((Codes.link_iff h b i x _).1.mp (by simpa [Codes.hit,rowCode] using hu)).symm,
   ((Codes.link_iff h b i x _).2.mp (by simpa [Codes.hit,rowCode] using hv)).symm⟩
end Erdos101.Board12
