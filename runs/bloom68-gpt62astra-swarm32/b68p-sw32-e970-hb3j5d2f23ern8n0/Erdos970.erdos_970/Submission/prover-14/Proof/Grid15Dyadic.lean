import Submission.Proof.Grid15Box

/-!
# Boxing an actual finite signed decomposition

`Tuple` stores the target separately from the ordered axes. `signature` takes
the integral base-two logarithm of **every** coordinate. `mask` checks only
numeric term membership; it never restricts the target or the Cartesian box.

The generic `select_terms` accepts arbitrary tags (including a tuple of divisor
pairs) and an arbitrary signed numerical discrepancy. `select_cofactor_box`
computes the entire volume budget itself from the path length, prime bounds and
the cofactor times the *actual product*. The only decomposition data required
are a finite set of numerical terms and their sum, not a pre-boxed sum.
-/

namespace Grid15.Box
open Finset

/-- Full primes in `[2^d,2^(d+1))`. No clipping at a sieve or ordering cut. -/
def primeDyad (d : ℕ) : Finset ℕ := (Ico (2^d) (2^(d+1))).filter Nat.Prime

theorem mem_primeDyad {d p : ℕ} : p ∈ primeDyad d ↔ p.Prime ∧ Nat.log 2 p = d := by
  simp only [primeDyad, mem_filter, mem_Ico]
  constructor
  · rintro ⟨⟨hl,hr⟩,hp⟩
    exact ⟨hp, Nat.log_eq_of_pow_le_of_lt_pow hl hr⟩
  · rintro ⟨hp,rfl⟩
    exact ⟨⟨Nat.pow_log_le_self _ hp.ne_zero, Nat.lt_pow_succ_log_self (by decide) p⟩, hp⟩

theorem card_primeDyad_le (d : ℕ) : (primeDyad d).card ≤ 2^d := by
  apply (card_filter_le ..).trans
  rw [Nat.card_Ico, pow_succ']; omega

/-- A point in the interior band `[2u,v/2]` certifies that the *whole*
chosen half-open target dyad has endpoints in `[u,v]`. -/
theorem primeDyad_band {d p : ℕ} (hp : p ∈ primeDyad d) {u v : ℝ}
    (hu : 2*u ≤ p) (hv : 2*(p : ℝ) ≤ v) : u ≤ (2 : ℝ)^d ∧ 2*(2 : ℝ)^d ≤ v := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp hp).1
  have hl : (2 : ℝ)^d ≤ p := by exact_mod_cast h₁
  have hr : (p : ℝ) < 2*(2 : ℝ)^d := by exact_mod_cast (show p < 2*2^d by simpa [pow_succ'] using h₂)
  constructor <;> linarith

/-- Values, or (with exactly the same order and arity) dyadic identifiers. -/
structure Tuple where
  n : ℕ
  axis : Fin n → ℕ
  last : ℕ
  deriving DecidableEq

namespace Tuple

def ofList (s : ℕ) (l : List ℕ) : Tuple := ⟨l.length, l.get, s⟩

/-- The target is stored first *in the key*; all remaining coordinates retain their order. -/
def ids (x : Tuple) := x.last :: List.ofFn x.axis

@[simp] theorem ids_ofList (s : ℕ) (l : List ℕ) : (ofList s l).ids = s :: l := by simp [ids, ofList]

theorem ofList_inj {s t : ℕ} {l m : List ℕ} : ofList s l = ofList t m ↔ s = t ∧ l = m := by
  constructor
  · intro h; simpa using congrArg ids h
  · rintro ⟨rfl, rfl⟩; rfl

theorem ids_injective : Function.Injective ids := by
  rintro ⟨n,p,s⟩ ⟨m,q,u⟩ eq
  obtain ⟨hs, hp⟩ := List.cons.inj eq
  have he : n = m := by simpa using congrArg List.length hp
  subst m; change s = u at hs; subst u
  have : p = q := List.ofFn_inj.mp hp
  cases this; rfl

def signature (x : Tuple) : Tuple := ⟨x.n, fun i => Nat.log 2 (x.axis i), Nat.log 2 x.last⟩

def axes (g : Tuple) (i : Fin g.n) : Finset ℕ := primeDyad (g.axis i)
def target (g : Tuple) : Finset ℕ := primeDyad g.last

def product (x : Tuple) : ℕ := x.last * ∏ i, x.axis i

def scale (g : Tuple) : ℕ := 2^g.last * ∏ i, 2^(g.axis i)
def volume (g : Tuple) : ℕ := g.target.card * ∏ i, (g.axes i).card

theorem scale_pos (g : Tuple) : 0 < g.scale := by
  exact Nat.mul_pos (pow_pos (by decide) _) (prod_pos fun _ _ => pow_pos (by decide) _)

theorem volume_le_scale (g : Tuple) : g.volume ≤ g.scale :=
  Nat.mul_le_mul (card_primeDyad_le _) (prod_le_prod' fun i _ => card_primeDyad_le (g.axis i))

def IsPrime (x : Tuple) : Prop := x.last.Prime ∧ ∀ i, (x.axis i).Prime

theorem scale_signature_le {x : Tuple} (h : x.IsPrime) : x.signature.scale ≤ x.product :=
  Nat.mul_le_mul (Nat.pow_log_le_self _ h.1.ne_zero)
    (prod_le_prod' fun i _ => Nat.pow_log_le_self _ (h.2 i).ne_zero)

/-- Bounds on the raw values and the *total* number of coordinates. -/
def Fits (M R : ℕ) (x : Tuple) : Prop := x.n+1 ≤ R ∧ x.last ≤ M ∧ ∀ i, x.axis i ≤ M

end Tuple

/-- Enumerate ALL ordered box signatures, including different arities, empty
axes and overlapping or repeated dyads. This family is independent of the terms. -/
def signatures (M R : ℕ) : Finset Tuple := (range R).biUnion fun n =>
  ((range (Nat.log 2 M+1)) ×ˢ Fintype.piFinset (fun _ : Fin n => range (Nat.log 2 M+1))).image
    (fun (v : ℕ × (Fin n → ℕ)) => (⟨n,v.2,v.1⟩ : Tuple))

theorem mem_signatures {g : Tuple} {M R : ℕ} : g ∈ signatures M R ↔ g.Fits (Nat.log 2 M) R := by
  constructor
  · intro hg
    obtain ⟨n,hn,hg⟩ := mem_biUnion.mp hg
    obtain ⟨⟨s,t⟩,hm,rfl⟩ := mem_image.mp hg
    obtain ⟨hs,ht⟩ := mem_product.mp hm
    exact ⟨mem_range.mp hn, Nat.lt_succ_iff.mp (mem_range.mp hs),
      fun i => Nat.lt_succ_iff.mp (mem_range.mp (Fintype.mem_piFinset.mp ht i))⟩
  · rintro ⟨hn,hs,ht⟩
    exact mem_biUnion.mpr ⟨g.n, mem_range.mpr hn, mem_image.mpr ⟨(g.last,g.axis),
      mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hs), Fintype.mem_piFinset.mpr
        (fun i => mem_range.mpr (Nat.lt_succ_iff.mpr (ht i)))⟩, rfl⟩⟩

theorem signature_mem {x : Tuple} {M R : ℕ} (h : x.Fits M R) : x.signature ∈ signatures M R :=
  mem_signatures.mpr ⟨h.1, Nat.log_mono_right (b := 2) h.2.1, fun i => Nat.log_mono_right (b := 2) (h.2.2 i)⟩

/-- No `r!` or multiplication by the number of paths: these are ordered dyad
identifiers, not factorizations of a product. `R` includes the target. -/
theorem card_signatures_le (M R : ℕ) : (signatures M R).card ≤ (Nat.log 2 M + 2)^R := by
  apply card_keys_le _ Tuple.ids (D := Nat.log 2 M+1) Tuple.ids_injective.injOn
  · intro g hg
    have h := mem_signatures.mp hg
    simp only [Tuple.ids, List.forall_mem_cons, List.forall_mem_ofFn_iff]
    exact ⟨Nat.lt_succ_of_le h.2.1, fun i => Nat.lt_succ_of_le (h.2.2 i)⟩
  · intro g hg; simpa [Tuple.ids] using (mem_signatures.mp hg).1

/-- Actual bounded tag code, not just an asymptotic estimate on the number of
signatures. It works on the entire signature family before any path test. -/
def signatureCode (M R : ℕ) : ↥(signatures M R) ↪ Fin ((Nat.log 2 M + 2)^R) := by
  have hd (g : ↥(signatures M R)) : ∀ a ∈ g.val.ids, a < Nat.log 2 M + 1 := by
    have h := mem_signatures.mp g.property
    simp only [Tuple.ids, List.forall_mem_cons, List.forall_mem_ofFn_iff]
    exact ⟨Nat.lt_succ_of_le h.2.1, fun i => Nat.lt_succ_of_le (h.2.2 i)⟩
  refine ⟨fun g => ⟨listKey (Nat.log 2 M+1) g.val.ids, listKey_lt_pow (hd g) ?_⟩, ?_⟩
  · simpa [Tuple.ids] using (mem_signatures.mp g.property).1
  · intro g v h
    exact Subtype.ext (Tuple.ids_injective (listKey_injOn _ (hd g) (hd v) (congrArg Fin.val h)))

/-- Change logarithm bases with an explicit constant, also for `M=0,1`. -/
theorem dyad_base_le (M : ℕ) : ((Nat.log 2 M : ℕ) : ℝ) + 2 ≤ 2 * (1 + Real.log M) := by
  have hb := Real.natLog_le_logb M 2
  rw [Real.logb, Nat.cast_ofNat] at hb
  have h₂ : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hm : Real.log M / Real.log 2 ≤ 2 * Real.log M := (div_le_iff₀ (Real.log_pos (by norm_num))).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left h₂ (Real.log_natCast_nonneg M)])
  linarith

theorem card_signatures_le_real (M R : ℕ) :
    ((signatures M R).card : ℝ) ≤ (2 * (1 + Real.log M))^R := by
  calc _ ≤ (((Nat.log 2 M : ℕ) : ℝ) + 2)^R := by exact_mod_cast card_signatures_le M R
       _ ≤ _ := pow_le_pow_left₀ (by positivity) (dyad_base_le M) _

/-- Common geometry, with completely arbitrary secondary tags. -/
def fullLayout {α : Type*} (G : Finset Tuple) (J : Tuple → Finset α) : Layout Tuple (fun _ => α) :=
  ⟨G, J, Tuple.n, Tuple.axes, Tuple.target⟩

abbrev Slot (α : Type*) := (g : Tuple) × (α × ℕ × (Fin g.n → ℕ))

/-- The canonical injection of actual ordered numerical terms into tagged full boxes. -/
def pack {α : Type*} (z : Tuple × α) : Slot α := ⟨z.1.signature, z.2, z.1.last, z.1.axis⟩

def unpack {α : Type*} (c : Slot α) : Tuple × α := (⟨c.1.n,c.2.2.2,c.2.2.1⟩, c.2.1)

@[simp] theorem unpack_pack {α : Type*} (z : Tuple × α) : unpack (pack z) = z := rfl

theorem pack_injective {α : Type*} : Function.Injective (@pack α) := fun _ _ h => congrArg unpack h

theorem pack_mem {α : Type*} {G : Finset Tuple} {J : Tuple → Finset α} {z : Tuple × α}
    (hg : z.1.signature ∈ G) (hj : z.2 ∈ J z.1.signature) (hp : z.1.IsPrime) :
    pack z ∈ (fullLayout G J).cells :=
  (Layout.mem_cells _).mpr ⟨hg,hj,mem_primeDyad.mpr ⟨hp.1,rfl⟩,
    Fintype.mem_piFinset.mpr (fun i => mem_primeDyad.mpr ⟨hp.2 i,rfl⟩)⟩

/-- The same numerical tuple cannot secretly belong to two distinct dyads.
No sorting, uniqueness of prime factorization, etc., is needed for this inverse. -/
theorem pack_unpack_of_mem {α : Type*} {G : Finset Tuple} {J : Tuple → Finset α} {c : Slot α}
    (hc : c ∈ (fullLayout G J).cells) : pack (unpack c) = c := by
  rcases c with ⟨⟨n,p,u⟩, j, s, t⟩
  have h := ((fullLayout G J).mem_cells.mp hc).2.2
  have hp : (fun i => Nat.log 2 (t i)) = p := funext fun i =>
    (mem_primeDyad.mp (Fintype.mem_piFinset.mp h.2 i)).2
  have hs : Nat.log 2 s = u := (mem_primeDyad.mp h.1).2
  refine Sigma.ext ?_ ?_
  · exact congrArg₂ (fun a s => (⟨n,a,s⟩ : Tuple)) hp hs
  · rfl

/-- A zero extension of a numeric coefficient table; neither its constructor
nor its membership test takes an error/label function. -/
def mask {α : Type*} [DecidableEq α] (T : Finset (Tuple × α)) (coef : Tuple × α → ℝ)
    (c : Slot α) : ℝ := if unpack c ∈ T then coef (unpack c) else 0

theorem sign_mask_abs_le_one {α : Type*} [DecidableEq α] (T : Finset (Tuple × α))
    {coef : Tuple × α → ℝ} (hw : ∀ z ∈ T, |coef z| ≤ 1) (b : Bool) (c : Slot α) :
    |sign b * mask T coef c| ≤ 1 := by
  rw [abs_mul, abs_sign, one_mul, mask]; split <;> simp_all

theorem mem_of_sign_mask_ne_zero {α : Type*} [DecidableEq α] {T : Finset (Tuple × α)}
    {coef : Tuple × α → ℝ} {b : Bool} {c : Slot α} (hc : sign b * mask T coef c ≠ 0) :
    unpack c ∈ T := by contrapose! hc; simp [mask,hc]

/-- Exact equality for signed (not necessarily factorable or label-independent)
*errors*, extended by a separate numerical coefficient/mask. -/
theorem sum_masked {α : Type*} [DecidableEq α] (T : Finset (Tuple × α))
    (G : Finset Tuple) (J : Tuple → Finset α) (coef err : Tuple × α → ℝ)
    (hm : ∀ z ∈ T, z.1.signature ∈ G ∧ z.2 ∈ J z.1.signature ∧ z.1.IsPrime) :
    ∑ z ∈ T, coef z * err z =
      ∑ c ∈ (fullLayout G J).cells, mask T coef c * err (unpack c) := by
  classical
  calc
    _ = ∑ c ∈ T.image pack, mask T coef c * err (unpack c) := by
      rw [sum_image pack_injective.injOn]; exact sum_congr rfl fun z hz => by simp [mask,hz]
    _ = _ := by
      apply sum_subset
      · rintro c hc; obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
        exact pack_mem (hm z hz).1 (hm z hz).2.1 (hm z hz).2.2
      · intro c hc hn
        have h : unpack c ∉ T := fun hz => hn (pack_unpack_of_mem hc ▸ mem_image_of_mem pack hz)
        simp [mask,h]

/-- Use this form, for example, with fixed `(flag,h,a₀,e,b)` and the divisor-tag
volume estimate. `coef` may depend on every ordered coordinate including the target. -/
theorem select_terms {α : Type*} [DecidableEq α] (T : Finset (Tuple × α))
    (G : Finset Tuple) (J : Tuple → Finset α) (coef err : Tuple × α → ℝ) {Q C : ℝ}
    (hm : ∀ z ∈ T, z.1.signature ∈ G ∧ z.2 ∈ J z.1.signature ∧ z.1.IsPrime)
    (hC : 0 < C) (hv : (((fullLayout G J).cells.card : ℕ) : ℝ) ≤ C) (hQ : 0 < Q)
    (h : Q ≤ |∑ z ∈ T, coef z * err z|) :
    ∃ g ∈ G, ∃ j ∈ J g, ∃ b : Bool, 0 < g.volume ∧ Q / C * g.volume ≤
      ∑ s ∈ g.target, ∑ t ∈ Fintype.piFinset g.axes,
        (sign b * mask T coef ⟨g,j,s,t⟩) * err (⟨g.n,t,s⟩,j) := by
  rw [sum_masked T G J coef err hm] at h
  obtain ⟨g,hg,j,hj,b,hv,hb⟩ := (fullLayout G J).select_abs _ hC hQ hv h
  refine ⟨g,hg,j,hj,b,hv,?_⟩
  apply hb.trans_eq
  apply sum_congr rfl; intro s hs
  apply sum_congr rfl; intro t ht
  exact (mul_assoc _ _ _).symm

/-- For data named by `(e,tag)`, recovering the product `e` proves injectivity
of any chosen ordered decomposition on the actual data. This does not assume
that an untagged tree occurrence is determined by its numerical value. -/
theorem decomposition_injOn {α : Type*} (T : Finset (ℕ × α)) (p : ℕ × α → Tuple)
    (he : ∀ z ∈ T, (p z).product = z.1) :
    Set.InjOn (fun z => (p z, z.2)) ↑T := by
  intro z hz v hv h
  exact Prod.ext ((he z hz).symm.trans ((congrArg (fun a : Tuple × α => a.1.product) h).trans
    (he v hv))) (congrArg (fun a : Tuple × α => a.2) h)

/-- Convert an actual decomposition to the finite set of terms used below,
without changing a signed sum. Distinct orders/occurrences can be kept in `α`. -/
theorem sum_decomposed {α : Type*} [DecidableEq α] (T : Finset (ℕ × α)) (p : ℕ × α → Tuple)
    (he : ∀ z ∈ T, (p z).product = z.1) (f : Tuple × α → ℝ) :
    ∑ z ∈ T, f (p z, z.2) = ∑ t ∈ T.image (fun z => (p z,z.2)), f t :=
  (sum_image (decomposition_injOn T p he)).symm

/-- Each genuine factor of a positive prime product bounded by `M` is bounded by `M`. -/
theorem Tuple.fits_of_product_le {x : Tuple} {M R : ℕ} (hr : x.n+1 ≤ R) (hp : x.IsPrime)
    (hM : x.product ≤ M) : x.Fits M R := by
  have h0 : 0 < x.product := Nat.mul_pos hp.1.pos (prod_pos fun i _ => (hp.2 i).pos)
  exact ⟨hr, (Nat.le_of_dvd h0 (dvd_mul_right ..)).trans hM, fun i =>
    (Nat.le_of_dvd h0 (dvd_mul_of_dvd_right (dvd_prod_of_mem x.axis (mem_univ i)) x.last)).trans hM⟩

/-- All cells of a tagged full box, even masked-out/unsorted cells, have bounded product. -/
theorem Tuple.full_product_le {g : Tuple} {s : ℕ} {t : Fin g.n → ℕ}
    (hs : s ∈ g.target) (ht : t ∈ Fintype.piFinset g.axes) :
    s * ∏ i, t i ≤ 2^(g.n+1) * g.scale := by
  have bound {p d : ℕ} (hp : p ∈ primeDyad d) : p ≤ 2 * 2^d := by
    simpa only [pow_succ'] using (mem_Ico.mp (mem_filter.mp hp).1).2.le
  calc _ ≤ (2*2^g.last) * ∏ i, (2*2^(g.axis i)) :=
            Nat.mul_le_mul (bound hs) (prod_le_prod' fun i _ => bound (Fintype.mem_piFinset.mp ht i))
       _ = _ := by rw [prod_mul_distrib]; simp [scale, pow_succ]; ring

/-- Literal dyad/cofactor total volume with no unknown counting constant. -/
theorem cofactor_volume_le {G : Finset Tuple} {M R : ℕ} (hG : G ⊆ signatures M R)
    {U : ℝ} (hU : 0 ≤ U) :
    (((fullLayout G (fun g => cofactors U g.scale)).cells.card : ℕ) : ℝ) ≤
      U * (2 * (1 + Real.log M))^R := by
  let D := fullLayout G (fun g => cofactors U g.scale)
  have h := D.total_volume_le (fun g => (g.scale : ℝ)) (H := 1) zero_le_one
    (fun g _ => by change (g.volume : ℝ) ≤ 1 * (g.scale : ℝ); rw [one_mul]; exact_mod_cast g.volume_le_scale)
    (fun g _ => cofactors_card_mul hU (Nat.cast_pos.mpr g.scale_pos))
  have hc := (Nat.cast_le (α := ℝ)).mpr (card_le_card hG) |>.trans (card_signatures_le_real M R)
  exact h.trans (by rw [one_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hc hU)

/-- The signed numeric weight used after selecting a key, secondary tag and sign bit. -/
def weight {α : Type*} [DecidableEq α] (T : Finset (Tuple × α)) (coef : Tuple × α → ℝ)
    (g : Tuple) (j : α) (b : Bool) (s : ℕ) (t : Fin g.n → ℕ) : ℝ := sign b * mask T coef ⟨g,j,s,t⟩

/-- f139 §4: a finite set of actual ordered tuples with an extra positive
integer `j`. The level hypothesis is on `j` times the *true product*, not on the
number of signatures or cells. For the sieve take `U = M L^k`. Additional
ordering, distinctness, endpoint and coprimality restrictions go in `T` alone.

Returns a nonzero-volume full prime box, its bounded cofactor, and a single
sign bit. The score is a genuine signed mean; the pointwise bound on its mask
holds even outside the selected box. Both the key and a nonzero mask have
actual term witnesses, so no assumptions on a fabricated/empty box are needed. -/
theorem select_cofactor_box (T : Finset (Tuple × ℕ)) (coef err : Tuple × ℕ → ℝ)
    {M R : ℕ} {U Q : ℝ} (hU : 0 < U) (hQ : 0 < Q)
    (ht : ∀ z ∈ T, z.1.Fits M R ∧ z.1.IsPrime ∧ 0 < z.2 ∧ (z.2 : ℝ) * z.1.product ≤ U)
    (hw : ∀ z ∈ T, |coef z| ≤ 1) (ha : Q ≤ |∑ z ∈ T, coef z * err z|) :
    ∃ g ∈ T.image (fun z => z.1.signature), ∃ j ∈ cofactors U g.scale, ∃ b : Bool,
      0 < g.volume ∧ (∀ s t, |weight T coef g j b s t| ≤ 1) ∧
      Q / (U * (2 * (1 + Real.log M))^R) ≤
        (∑ s ∈ g.target, ∑ t ∈ Fintype.piFinset g.axes,
          weight T coef g j b s t * err (⟨g.n,t,s⟩,j)) / g.volume := by
  let G := T.image (fun z => z.1.signature)
  have hG : G ⊆ signatures M R := by
    rintro g hg; obtain ⟨z,hz,rfl⟩ := mem_image.mp hg; exact signature_mem (ht z hz).1
  have hj (z : Tuple × ℕ) (hz : z ∈ T) : z.2 ∈ cofactors U z.1.signature.scale := by
    obtain ⟨_,hp,h0,hle⟩ := ht z hz
    exact (mem_cofactors (Nat.cast_pos.mpr z.1.signature.scale_pos)).mpr ⟨h0,
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Tuple.scale_signature_le hp))
        (Nat.cast_nonneg z.2)).trans hle⟩
  obtain ⟨g,hg,j,hj,b,hv,h⟩ := select_terms T G (fun g => cofactors U g.scale) coef err
    (fun z hz => ⟨mem_image_of_mem _ hz,hj z hz,(ht z hz).2.1⟩)
    (by positivity) (cofactor_volume_le hG hU.le) hQ ha
  exact ⟨g,hg,j,hj,b,hv,fun s t => sign_mask_abs_le_one T hw b ⟨g,j,s,t⟩,
    (le_div_iff₀ (Nat.cast_pos.mpr hv)).mpr h⟩

end Grid15.Box
