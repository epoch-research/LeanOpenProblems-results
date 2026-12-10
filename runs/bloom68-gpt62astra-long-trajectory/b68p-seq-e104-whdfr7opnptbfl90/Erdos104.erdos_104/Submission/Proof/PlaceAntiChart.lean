import Submission.Proof.PlaceAntiJets
import Submission.Proof.PlaceEqualSlopes

/-! # Site-injective numerical input and transverse child currency
Only polynomial graphs of degree at most two are used. Field readings use
a finite generated subfield before applying the complex input. -/
namespace PlaceAnti
noncomputable section
open SecantZoom PlaceOrder PlaceEqual Finset
open scoped Classical
universe u
variable {k : Type*} [Field k] {T : Table}

structure Quad (k : Type*) where
  I : k
  L : k
  Q : k

def Quad.eval (p : Quad k) (x : k) := p.I+p.L*x+p.Q*x^2

def Reads2 (T : Table) (a b : ℂ → Quad k) (v : ℂ → k) (z : ℂ → Point k) := ∀ h∈T.sites,
    (z h).2=(a (T.w h 0)).eval (z h).1 ∧ (z h).2=(b (T.w h 1)).eval (z h).1 ∧ (z h).1=v (T.w h 2)
def Numerical (T : Table) := ∃ (a b : ℂ → Quad ℂ) (v : ℂ → ℂ) (z : ℂ → Point ℂ), Reads2 T a b v z ∧ Set.InjOn z T.sites
abbrev Input := ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ n≥N, ∀ T : Table, T.pins.card≤n → Dedicated T → Numerical T → mass T ≤ ε*(n:ℝ)^2

theorem Input.law (H : Input) : Law Numerical := by
  intro ε he; obtain ⟨N,cap⟩ := H (ε/27) (by positivity)
  refine ⟨(N:ℝ)^2,sq_nonneg _,fun T ⟨a,b,v,z,r,inj⟩ => ?_⟩
  rcases le_total N T.pins.card with hn|hn
  · obtain ⟨S,hs,m,d⟩ := dedicate T; have c := cap T.pins.card hn _ (card_le_card (T.used_subset hs)) d ⟨a,b,v,z,fun h hh => r h (hs hh),inj.mono hs⟩
    have m' : mass T≤27*mass (T.restrict S hs) := by exact_mod_cast m
    dsimp only [size]; linarith only [c,m',sq_nonneg (N:ℝ)]
  · have m : mass T ≤ (size T)^2 := by exact_mod_cast T.sites_le
    linarith only [m,pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hn : size T≤N) 2,mul_nonneg he.le (sq_nonneg (size T))]

theorem Input.aff (H : Input) : StaticChart := by
  intro ε he; obtain ⟨N,cap⟩ := H.law.threshold he; refine ⟨N,fun n hn T hp l F z r inj => cap _ hn _ hp ⟨fun p => ⟨F.i p,l.s p,0⟩,fun p => ⟨F.j p,l.t p,0⟩,F.v,z,?_,inj⟩⟩
  intro h hh; simpa [Quad.eval,Slopes.A,Slopes.B,add_comm] using r h hh

theorem numerical_of_reads [CharZero k] {a b : ℂ → Quad k} {v z} (r : Reads2 T a b v z) (inj : Set.InjOn z T.sites) : Numerical T := by
  let gens := T.pins.biUnion (fun p => {(a p).I,(a p).L,(a p).Q,(b p).I,(b p).L,(b p).Q,v p}) ∪ T.sites.biUnion (fun h => {(z h).1,(z h).2})
  let F := Subfield.closure (gens:Set k); let φ := (embeds_finite_part gens).some
  let f (x:k) : ℂ := if h : x∈F then φ ⟨x,h⟩ else 0
  let lift (G : Quad k) : Quad ℂ := ⟨f G.I,f G.L,f G.Q⟩
  have fm {x} (hx : x∈F) : f x=φ ⟨x,hx⟩ := dif_pos hx
  have site {h} (hh:h∈T.sites) : (z h).1∈F ∧ (z h).2∈F := by constructor <;> apply Subfield.subset_closure <;> apply mem_union_right <;> apply mem_biUnion.mpr <;> exact ⟨_,hh,by simp⟩
  let incl (G : Quad k) := G.I∈F ∧ G.L∈F ∧ G.Q∈F
  have pin {p} (hp:p∈T.pins) : incl (a p) ∧ incl (b p) := by
    dsimp only [incl]; refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩ <;> apply Subfield.subset_closure <;> apply mem_union_left <;> apply mem_biUnion.mpr <;> exact ⟨_,hp,by simp⟩
  have read {G : Quad k} {x y : k} (inc : incl G) (hx:x∈F) (hy:y∈F) (ok : y=G.eval x) : f y=(lift G).eval (f x) := by
    obtain ⟨i,l,q⟩ := inc; simp only [lift,Quad.eval,fm hx,fm hy,fm i,fm l,fm q,←map_pow,←map_mul,←map_add]; exact congrArg φ (Subtype.ext ok)
  exact ⟨lift ∘ a,lift ∘ b,f ∘ v,fun h => (f (z h).1,f (z h).2),fun h hh => ⟨read (pin (T.pin_mem _ hh 0)).1 (site hh).1 (site hh).2 (r h hh).1,read (pin (T.pin_mem _ hh 1)).2 (site hh).1 (site hh).2 (r h hh).2.1,congrArg f (r h hh).2.2⟩,fun h hh g hg e => inj hh hg (Prod.ext (by have q := congrArg Prod.fst e; change f _=f _ at q; rw [fm (site hh).1,fm (site hg).1] at q; exact congrArg Subtype.val (φ.injective q)) (by have q := congrArg Prod.snd e; change f _=f _ at q; rw [fm (site hh).2,fm (site hg).2] at q; exact congrArg Subtype.val (φ.injective q)))⟩

theorem cut_bill {P : Table → Prop} {ε L : ℝ} (he : 0≤ε) (cap : ∀ T,P T → mass T≤ε*(size T)^2+L) {S : Finset ℂ} (hs:S⊆T.sites) (p:P (T.restrict S hs)) : (S.card:ℝ)≤ε*(size T)^2+L :=
  (cap _ p).trans (add_le_add_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card (T.used_subset hs))) 2) he) _)

theorem occupied2 (H : Input) {ε : ℝ} (he : 0<ε) : ∃ L : ℝ, 0≤L ∧ ∀ {k : Type*} [Field k] [CharZero k] (T : Table) (a b : ℂ → Quad k) v z,
    Reads2 T a b v z → ((cells T z).card:ℝ) ≤ ε*(size T)^2+L := by
  obtain ⟨L,hL,cap⟩ := H.law ε he; refine ⟨L,hL,fun T a b v z r => ?_⟩
  obtain ⟨S,hs,inj,card⟩ := representatives T.sites z
  have h := cut_bill he.le cap hs (numerical_of_reads (T:=T.restrict S hs) (a:=a) (b:=b) (v:=v) (fun h hh => r h (hs hh)) inj)
  rwa [card] at h

theorem additive_law {P} (H : Input) (L : Law P) : Law (AdditiveCells P) := by
  apply split_law L.relative 1; intro η he; obtain ⟨K,hK,occ⟩ := occupied2.{0} H he
  refine ⟨K,hK,fun T ⟨x,y,s,eq,cert⟩ => ?_⟩; let z h := (x (T.w h 2),y (T.w h 0)); let cv (u : ℤ × ℤ) : Point ℂ := (u.1,u.2)
  have h := additive_exposure T x y s eq
  refine ⟨ℤ × ℤ,z,h.1,h.2.1,h.2.2,cert,?_⟩
  have inj : Function.Injective cv := fun _ _ e => Prod.ext (Int.cast_injective (α:=ℂ) (congrArg Prod.fst e)) (Int.cast_injective (α:=ℂ) (congrArg Prod.snd e))
  have cost := occ (k:=ℂ) T (fun p => ⟨y p,0,0⟩) (fun p => ⟨-(s p:ℂ),1,0⟩) (fun p => (x p:ℂ)) (cv ∘ z) (fun h hh => by simp [cv,z,Quad.eval,eq h hh])
  rwa [cells_embed cv inj] at cost

/-- Actual auxiliary transverse slopes. Zero ordinate differences are allowed
before the injectivity shear. -/
structure Weak (K : Type*) [Field K] (C : Clock K) (T : Table) where
  x : ℂ → K
  y : ℂ → K
  inj : Set.InjOn (fun h => (x h,y h)) T.sites
  slope : Fin 3 → ℂ → C.k
  diff : ∀ h∈T.sites,slope 0 (T.w h 0)≠slope 1 (T.w h 1)
  low : ∀ f∈T.sites,∀ g∈T.sites,f≠g → ∀ i,i≠2 → T.w f i=T.w g i → x f≠x g ∧ C.Slope (x f-x g) (y f-y g) (slope i (T.w f i))
  high : ∀ f∈T.sites,∀ g∈T.sites,f≠g → T.w f 2=T.w g 2 → C.v (x f-x g)<C.v (y f-y g)

variable {K : Type u} [Field K] {C : Clock K}

theorem shear_pair (x y : ℂ → K) (inj : Set.InjOn (fun h => (x h,y h)) T.sites) :
    ∃ e : K, (G C).Deep 0 e ∧ Set.InjOn (fun h => x h+e*y h) T.sites := by
  let bad (p : ℂ × ℂ) := (x p.2-x p.1)/(y p.1-y p.2)
  let F := insert 0 ((T.sites ×ˢ T.sites).image (fun p => C.ord (bad p)))
  obtain ⟨m,_,mx⟩ := exists_max_image F id (insert_nonempty ..); have h0 : 0≤m := mx 0 (mem_insert_self ..)
  refine ⟨C.π^(m+1),(pi_scale C _).deep (by omega),fun h hh g hg eq => ?_⟩
  dsimp only at eq
  by_cases same : y h=y g
  · rw [same] at eq; exact inj hh hg (Prod.ext (add_right_cancel eq) same)
  have e : C.π^(m+1)=bad (h,g) := (eq_div_iff (sub_ne_zero.mpr same)).mpr (by linear_combination eq)
  have hh' : C.ord (bad (h,g))≤m := mx _ (mem_insert_of_mem (mem_image_of_mem _ (mem_product.mpr ⟨hh,hg⟩)))
  rw [←e,clock_ord (pi_scale C _)] at hh'; omega

/-- Two common infinitesimal linear shears; these do not touch the bars. -/
def Weak.exact (W : Weak K C T) : Exact C.digits T := by
  let a := (shear_pair (C:=C) W.x W.y W.inj).choose; obtain ⟨ha,hx⟩ := (shear_pair (C:=C) W.x W.y W.inj).choose_spec
  let x h := W.x h+a*W.y h; let b := (shear C T.sites x W.y hx).choose; obtain ⟨hb,hy⟩ := (shear C T.sites x W.y hx).choose_spec
  let y' h := W.y h+b*x h
  have dx f g : x f-x g=W.x f-W.x g+a*(W.y f-W.y g) := by dsimp [x]; ring
  have dy f g : y' f-y' g=W.y f-W.y g+b*(x f-x g) := by dsimp [y']; ring
  have ea : Res C a 0 := deep_res.mp ha; have eb : Res C b 0 := deep_res.mp hb
  have low {f g} (hf:f∈T.sites) (hg:g∈T.sites) (ne:f≠g) (i) (ni:i≠2) (e:T.w f i=T.w g i) : C.Slope (x f-x g) (y' f-y' g) (W.slope i (T.w f i)) := by
    obtain ⟨dif,sl⟩ := W.low f hf g hg ne i ni e; change Res C _ _ at sl ⊢
    let t := (W.y f-W.y g)/(W.x f-W.x g); have unit : Res C (1+a*t) 1 := by simpa using res_add (show Res C 1 1 from ⟨one_mem _,map_one _⟩) (ea.mul sl)
    have val := at_res unit one_ne_zero; have rd := res_add (res_div_unit sl val unit) eb
    have xn := sub_ne_zero.mpr (hx.ne hf hg ne); change x f-x g≠0 at xn
    have eq : (y' f-y' g)/(x f-x g)=t/(1+a*t)+b := by
      rw [dy,add_div,mul_div_cancel_right₀ _ xn,dx]; dsimp only [t] at *; field_simp [sub_ne_zero.mpr dif,val.nz]
    rw [eq]; simpa only [div_one,add_zero] using rd
  apply C.exact T x y' (W.slope 0) (W.slope 1) hx hy W.diff (fun _ hf _ hg ne e => low hf hg ne 0 (by decide) e) (fun _ hf _ hg ne e => low hf hg ne 1 (by decide) e)
  intro f hf g hg ne e; have lt := W.high f hf g hg ne e; have pos := lt_of_le_of_lt zero_le lt
  have small : C.v a<1 := by simpa [Gauge.Deep,G,clockGauge] using (show (G C).Deep 0 a from ha)
  have sm : C.v b<1 := by simpa [Gauge.Deep,G,clockGauge] using (show (G C).Deep 0 b from hb)
  have lt' : C.v (x f-x g)<C.v (W.y f-W.y g) := by rw [dx]; exact C.v.map_add_lt lt (by rw [map_mul]; exact mul_lt_of_lt_one_left pos small)
  have ord : C.v (y' f-y' g)=C.v (W.y f-W.y g) := by rw [dy,C.v.map_add_eq_of_lt_left (by rw [map_mul]; exact (mul_le_of_le_one_left zero_le sm.le).trans_lt lt')]
  exact (G C).anti.lt_iff_gt.mp (by rw [←clock_at C _ (sub_ne_zero.mpr (hx.ne hf hg ne)),←clock_at C _ (sub_ne_zero.mpr (hy.ne hf hg ne))]; change C.v (x f-x g)<C.v (y' f-y' g); rwa [ord])

abbrev TransChild (T : Table) := ∃ (K : Type u) (_ : Field K) (C : Clock K) (_ : CharZero C.k), Nonempty (Weak K C T)
theorem transverse_law (H : Input) : Law TransChild.{u} := by
  intro ε he; obtain ⟨N,cap⟩ := exact_square.{u,u} H.aff ε he
  refine ⟨(N:ℝ)^2,sq_nonneg _,fun T ⟨K,inst,C,cz,⟨E⟩⟩ => ?_⟩
  rcases le_total N T.pins.card with h|h
  · exact (cap _ h E.exact le_rfl).trans (le_add_of_nonneg_right (sq_nonneg _))
  · have m : mass T≤(size T)^2 := by exact_mod_cast T.sites_le
    exact (m.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) 2)).trans (le_add_of_nonneg_left (mul_nonneg he.le (sq_nonneg _)))
end
end PlaceAnti
