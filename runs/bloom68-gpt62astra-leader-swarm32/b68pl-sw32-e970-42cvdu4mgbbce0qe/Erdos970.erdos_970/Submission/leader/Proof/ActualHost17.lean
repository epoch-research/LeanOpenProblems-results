import Submission.Proof.Guard17
import Submission.Proof.Uniform18
import Submission.Proof.UsedKeys18
import Submission.Proof.DivSubpower17

/-! Fiscal deletion on the actual factorial shelf and natural parent signatures. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.ActualHost17
open Finset Filter ShelfFiscal17 DivEnergy17 BookCost17 ShellPrice17
open Brun18 Brun18.DelMeso Brun18.DelMeso.Keys
noncomputable section
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 512

attribute [local irreducible] Meso17.scale Meso17.wheel Meso17.head Meso17.upper Meso17.lower
  Meso17.tags band gridW meshBase w low lease threshold

/-- True inputs on a dyadic rectangle. The second arm may be larger than the rough dyad. -/
structure Instance {κ : Type*} (H g j K N A' ell : ℕ) (M : ℕ→ℕ) (α : ℝ)
    (x : Run) (d : Scheme ℕ κ) : Prop where
  a_big : H ≤ x.A^K
  e_big : H ≤ A'^K
  n_big : H ≤ N^K
  n_poly : N ≤ H^K
  n_area : N ≤ M H * x.A * A'
  primes : ∀p∈x.S, p.Prime ∧ p ≤ (gridW g H)^2
  e_sub : survivors A' A' x.S ⊆ x.E
  bad_sub : x.B ⊆ survivors x.A x.A x.S ×ˢ x.E
  dense : α*(survivors x.A x.A x.S).card*x.E.card ≤ x.B.card
  bands : d.bands = band 5 H
  level : d.level = radius
  probes : d.probes = Meso17.shell
  tbound : d.tests.card ≤ (gridW g H)^j
  period : ∀s∈d.bands,∀k∈d.tests,0 < d.period s k
  menus : ∀s∈d.bands,∀k∈d.tests,(menu (d.period s k) ((d.probes s).sup id*(ell+1))).card ≤ M H
  stride : 0 < x.g
  cutoff : x.θ = threshold g j H
  admissible : x.Admissible N ell
  detects : ∀y∈x.B,∀s∈d.bands,∀q∈d.probes s,q∣y.1 → ∃k∈d.tests,
    d.test s k q (length x.b x.Y (CloudBook.stride x.g y)) (trueRow x.b (d.period s k) (CloudBook.stride x.g y))
  rare : ∀s∈d.bands,∀k∈d.tests,∀y∈x.active d s k,∀q∈d.probes s,
    (catalog (d.test s k q) (d.period s k) q (x.sig d s k y)).card * (gridW g H)^(2*(j+2)+8) ≤ q

/-- No low-height line assumption: every form obeys the output fiscal height bound. -/
def Wins (x : Run) (α : ℝ) (H N G : ℕ) := ∃F : Finset Brun18.DelMeso.Form,
  (∀f∈F, 0 < f.1 ∧ f.1≤4*G^8 ∧ f.2.natAbs≤8*N*G^8) ∧
  ∃h∈F.image ratio, (α/4)^2 * (survivors x.A x.A x.S).card * x.E.card ≤
    (hosted (rep x.b) F (Meso17.tags 5 (Meso17.scale H)) x.B h).card

private theorem form_count {ι κ σ : Type*} (C : CloudBook.Catalog ι κ σ) (raw : Book ι κ ℕ)
    {M G : ℕ} (hkey : ∀ s ∈ raw.bands, ∀ k ∈ raw.tests, (C.keys s k).card ≤ M)
    (hcount : ∀ s ∈ raw.bands, ∀ k ∈ raw.tests, ∀ v ∈ C.keys s k, (C.F s k v).card ≤ G^3) :
    (C.lines raw).card ≤ raw.bands.card * raw.tests.card * M * G^3 := by
  classical
  apply (C.card_lines_le raw).trans
  calc C.formBudget raw ≤ ∑ _s ∈ raw.bands, ∑ _k ∈ raw.tests, M * G^3 := by
         refine sum_le_sum fun s hs ↦ sum_le_sum fun k hk ↦ ?_
         exact (calc (∑ v ∈ C.keys s k, (C.F s k v).card) ≤ ∑ _v ∈ C.keys s k, G^3 :=
                        sum_le_sum fun v hv ↦ hcount s hs k hk v hv
                     _ = (C.keys s k).card * G^3 := by simp
                     _ ≤ _ := Nat.mul_le_mul_right _ (hkey s hs k hk))
       _ = _ := by simp [Nat.mul_assoc]

/-- Uniform for all sufficiently large heights, not choosing the book before precision. -/
theorem extract {κ : Type*} {g K : ℕ} (hg : 0 < g) (hk : 0 < K) (j : ℕ)
    {M : ℕ→ℕ} (hm : LowPoly M) {α : ℝ} (ha : 0 < α) (ha' : α ≤ 1) :
    ∀ᶠH:ℕ in atTop, ∀N A' ell:ℕ, ∀x:Run, ∀d:Scheme ℕ κ,
    Instance H g j K N A' ell M α x d → Wins x α H N (price j M H) := by
  classical
  have hE : Small (rent j M) := ((lease_poly hm j).pow 12).small
  obtain ⟨s,uniform⟩ := Book.one_host_uniform (ι:=ℕ) (κ:=κ) α ha ha'
  have setup' := setup hg hk j s hm ha (tauTop_small _ DivSubpower17.divisors_subpower)
  have dict := (Run.used_dictionary (ι:=ℕ) (κ:=κ) (a:=5) (by decide) (by decide) hg hk (j+2) hE).2
  filter_upwards [setup',dict,(grid_tends hg).eventually_gt_atTop 0] with H z ready vpos
  intro N A' ell x d I
  have npos : 0 < N := by
    by_contra! hn
    have e:=I.n_big; rw [Nat.eq_zero_of_le_zero hn,zero_pow hk.ne'] at e; have:=z.outer; omega
  have scope : ∀s∈d.bands,∃i∈band 5 H,d.probes s=Meso17.shell i :=
    fun s hs=>⟨s,I.bands ▸ hs,congrFun I.probes s⟩
  have hθ : 1 ≤ ((gridW g H ^ (j+2):ℕ):ℝ) * x.θ := by
    rw [I.cutoff, threshold, Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero _ (by exact_mod_cast vpos.ne'))]
  obtain ⟨C,key,_,cover,inc⟩ := ready N I.n_big I.n_poly x d ell I.admissible I.stride scope I.period hθ I.rare
  let raw := x.book d
  let bk := C.book raw x.A x.g x.S x.E x.θ
  let F := C.lines raw
  let P := Meso17.tags 5 (Meso17.scale H)
  let b : ℕ := (gridW g H)^2
  have band' : bk.bands=band 5 H := I.bands
  have probes' : bk.probes=Meso17.shell := I.probes
  have level' : bk.level=radius := I.level
  have pool : bk.pool=P := by rw [Book.pool,band',probes']; simp only [P,Meso17.tags,Meso17.shells,band]
  have cn : ∀si∈d.bands,∀k∈d.tests,(C.keys si k).card ≤ M H := by
    intro si hs k hk'; simpa only [key] using I.menus si hs k hk'
  have hbnd : ∀f∈F,0<f.1 ∧ f.1≤4*(price j M H)^8 ∧ f.2.natAbs≤8*N*(price j M H)^8 :=
    (C.every_iff raw).mp (fun si hs k ht v hv=>(inc si hs k ht v hv).2.1)
  have fcard : F.card≤(band 5 H).card*d.tests.card*M H*(price j M H)^3 := by
    rw [←I.bands]
    exact form_count C raw cn (fun si hs k ht v hv=>(inc si hs k ht v hv).1)
  have vlow : 1≤(b+1:ℝ)*vol x.S recp := volume_lower x.S I.primes
  have dpop := (deep_survivors x.A x.A b x.S z.depth I.primes (z.slot_price x.A I.a_big).1).1
  have epop := (deep_survivors A' A' b x.S z.depth I.primes (z.slot_price A' I.e_big).1).1.trans
    (by exact_mod_cast card_le_card I.e_sub : ((survivors A' A' x.S).card:ℝ) ≤ x.E.card)
  have bd := Guard17.guard hg hk z I.a_big I.e_big npos I.n_poly I.n_area x.S (vol x.S recp) I.primes vlow
    dpop epop d.tests C.keys C.X F I.tbound (fun si hs=>cn si (I.bands ▸ hs))
    (fun si hs k ht v hv=>(inc si (I.bands ▸ hs) k ht v hv).2.2) bk.cloudCost
    (by simpa only [CloudBook.Catalog.cloudBudget,bk,raw,Run.book,Scheme.raw,I.bands,I.probes] using C.cloudCost_le raw x.A x.g x.S x.E x.θ)
    fcard (fun f hf=>(hbnd f hf).2) (fun m=>obstruction_bound F P m)
  have ranges : bk.Ranges x.A b 8 := by
    rw [Book.Ranges,band',probes',level']
    exact ⟨fun _ _ _ _ ij=>Meso17.disj ij,bd.intervals⟩
  have dct : bk.Detects x.B := d.detects x.b x.Y x.g x.B
    (fun si _ q hq=>(Meso17.shell_info (I.probes ▸ hq)).1.pos) (fun y hy=>(I.admissible.2 y hy).1) I.detects
  have lines : bk.HasLines x.A x.g x.S x.E (rep x.b) F x.θ := C.hasLines raw cover
  have hh := uniform bk x.A b 8 x.g x.S x.E (rep x.b) F x.B x.θ
    (I.cutoff ▸ bd.threshold_low) bd.width I.primes (pool ▸ bd.prime) (pool ▸ bd.separate)
    (pool ▸ bd.mass) (pool ▸ bd.concentration) ranges I.bad_sub dct lines (rep_compatible x.b)
    (fun f hf=>(hbnd f hf).1) (I.cutoff ▸ bd.threshold_light) (pool ▸ bd.cloud) (pool ▸ bd.collisions) bd.nonempty I.dense
  rw [pool] at hh
  exact ⟨F,hbnd,hh⟩

end
end Erdos970.ActualHost17
