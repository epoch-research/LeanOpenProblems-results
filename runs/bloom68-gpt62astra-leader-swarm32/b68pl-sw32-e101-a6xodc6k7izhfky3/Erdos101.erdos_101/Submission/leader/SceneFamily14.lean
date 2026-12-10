import Submission.TemplateMotion14

/-! Coherent finite premodel for the two-stage motion ultraproduct.  The source finite types,
selected marks, actual true copy and chart polynomials travel together at each index. -/
namespace Erdos101.SceneFamily14
open Classical Finset EuclideanGeometry Matrix MvPolynomial Filter Erdos101.TemplatePrep14
open scoped Matrix
noncomputable section

/-- Raw pictures supplied by either sort of multicopy extraction. Only cardinal bounds and
ordinary real pictures and pair projections are requested. All label types can depend on n. -/
structure Raw (K n m : ℕ) where
  E : Type
  V : Type
  marks : Finset E
  verts : Finset V
  row : E → Fin 3 → V
  anchor : E → ℝ²
  label : Fin m → V → ℝ²
  host : Set ℝ²
  pictures : Pictures marks row verts anchor label host
  pair : ∀ i j : Fin 3, i≠j → Set.InjOn (fun e => (row e i,row e j)) marks
  static_pair : ∀ i, Set.InjOn (fun e => (anchor e,row e i)) marks
  rows_le : verts.card ≤ n
  anchors_le : (marks.image anchor).card ≤ n
  hot : n^2 ≤ K*marks.card

abbrev Vars (K:ℕ) := Fin (24*(2*(9*K))^2) × Fin 3

/-- The finite data after the seed construction. No pre-fixed limit field, chart, or
nonlinear moving curves are assumed (those are downstream). -/
structure Panel (K n m : ℕ) where
  E : Type
  A : Type
  R : Type
  [eFin : Fintype E]
  [aFin : Fintype A]
  [rFin : Fintype R]
  [eSome : Nonempty E]
  [aSome : Nonempty A]
  [rSome : Nonempty R]
  pin : E → A
  row : Fin 3 → E → R
  static : A ↪ ℝ²
  moving : Fin m × R ↪ ℝ²
  host : Set ℝ²
  cap : NonCollinearFor 5 host
  old_in : ∀ a,static a ∈ host
  new_in : ∀ c r,moving (c,r)∈host
  disjoint : ∀ c r a, moving (c,r)≠static a
  row_inj : ∀ e, Function.Injective fun j => row j e
  pair : ∀ i j : Fin 3, i≠j → Function.Injective fun e => (row i e,row j e)
  static_pair : ∀ j, Function.Injective fun e => (pin e,row j e)
  triple_inj : Function.Injective (fun e => (univ : Finset (Fin 3)).image (fun j => row j e))
  line : ∀ c e, Collinear ℝ (insert (static (pin e)) (Set.range fun j => moving (c,row j e)))
  rows_le : Fintype.card R ≤ n
  anchors_le : Fintype.card A ≤ n
  hot : n^2 ≤ 2*(9*K)*Fintype.card E
  chart : Chart ℂ (Vars K) R (Fin m) (fun c r j => (hom (moving (c,r)) j:ℂ)) 4

attribute [instance] Panel.eFin Panel.aFin Panel.rFin Panel.eSome Panel.aSome Panel.rSome

/-- Prepare a finite panel from actual capped pictures. Removing permutations of a red triple
at the start lets terminal hereditary patch extraction use genuinely distinct event packets. -/
theorem Raw.panel {K n m : ℕ} (M : Raw K n m) (hK:0<K) (hn : 4*(2*(9*K))≤n) (hm : 0 < m) :
    Nonempty (Panel K n m) := by
  classical
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have h := M.pictures
  obtain ⟨N,hN,hin,hs⟩ := thin_triples M.marks M.row h.distinct (M.pair 0 1 (by decide))
  have hu : pairUnique N (tri M.row) := fun e he f hf x hx y hy hn hx' hy' =>
    hin he hf (h.same_support 0 (hN he) (hN hf) hx hy hn hx' hy')
  have hd' : n^2≤(9*K)*N.card := by
    calc
      _ ≤ _ := M.hot
      _ ≤ K*(9*N.card) := Nat.mul_le_mul_left _ hs
      _ = _ := by ring
  obtain ⟨R,hRT,hq,hdeg,hZ⟩ := prepared_chart N (tri M.row) M.verts
    (fun c x => hom (M.label c x)) (fun e => hom (M.anchor e)) (9*K) n hn (by positivity)
    M.rows_le hd' (fun e he => h.supported e (hN he)) (fun e he => tri_card (h.distinct e (hN he)))
    hu (fun _ _ _ => hom_ne _) (fun c _ he _ hx _ hz => h.row_trace c (hN he) hx hz)
  let Q := keep N (tri M.row) R
  have hQN : Q⊆N := filter_subset ..
  have hQM := hQN.trans hN
  have hR (e:Q) : tri M.row e.val ⊆ R := (mem_filter.mp e.2).2
  have hq' : Q.Nonempty := by
    apply card_pos.mp
    have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
    exact Nat.pos_of_mul_pos_left ((pow_pos hn' _).trans_le hq)
  let Z := Q.image M.anchor
  let pin (e:Q) : Z := ⟨M.anchor e,mem_image_of_mem _ e.2⟩
  let row (j:Fin 3) (e:Q) : R := ⟨M.row e j,hR e (mem_image_of_mem _ (mem_univ j))⟩
  let X : Fin m × R ↪ ℝ² := ⟨fun v => M.label v.1 v.2, by
    rintro ⟨c,x⟩ ⟨d,y⟩ eq; obtain ⟨hc,hy⟩ := h.joint c d x (hRT x.2) y (hRT y.2) eq
    exact Prod.ext hc (Subtype.ext hy)⟩
  have project (e:Q) : (univ.image (fun j => row j e)).image Subtype.val = tri M.row e.val := by
    rw [image_image]; rfl
  obtain ⟨e₀,he₀⟩ := hq'
  refine ⟨{
    E := Q, A := Z, R := R, eSome := ⟨⟨e₀,he₀⟩⟩, aSome := ⟨pin ⟨e₀,he₀⟩⟩,
    rSome := ⟨row 0 ⟨e₀,he₀⟩⟩, pin := pin, row := row, static := Function.Embedding.subtype _,
    moving := X, host := M.host, cap := h.cap, old_in := ?_, new_in := ?_, disjoint := ?_,
    row_inj := ?_, pair := ?_, static_pair := ?_, triple_inj := ?_, line := ?_, rows_le := ?_,
    anchors_le := ?_, hot := ?_, chart := hZ.some }⟩
  · rintro ⟨a,ha⟩; obtain ⟨e,he,rfl⟩ := mem_image.mp ha; exact h.pivot e (hQM he)
  · intro c x; exact h.moving c x (hRT x.2)
  · rintro c x ⟨a,ha⟩; obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    exact h.separate e (hQM he) c x (hRT x.2)
  · intro e i j eq; exact h.distinct e (hQM e.2) (congrArg Subtype.val eq)
  · intro i j hj e f eq
    exact Subtype.ext (M.pair i j hj (hQM e.2) (hQM f.2) (congrArg (Prod.map Subtype.val Subtype.val) eq))
  · intro j e f eq
    exact Subtype.ext (M.static_pair j (hQM e.2) (hQM f.2) (congrArg (Prod.map Subtype.val Subtype.val) eq))
  · intro e f eq; apply Subtype.ext; apply hin (hQN e.2) (hQN f.2)
    rw [←project e,←project f]; convert congrArg (image (fun x : R => (x : M.V))) eq using 1 <;> ext <;> simp
  · intro c e; apply (h.line c e (hQM e.2)).subset
    intro z hz; obtain h'|⟨j,rfl⟩ := hz
    · exact mem_insert.mpr (Or.inl h')
    · exact mem_insert_of_mem (mem_image_of_mem _ (mem_image_of_mem _ (mem_univ j)))
  · simpa using (card_le_card hRT).trans M.rows_le
  · simpa using (card_le_card (image_subset_image hQM (f:=M.anchor))).trans M.anchors_le
  · simpa only [Fintype.card_coe] using hq
variable {K n m : ℕ}
namespace Panel
variable (B : Panel K n m)

abbrev Sites := B.A ⊕ B.R

def pts (u : Fin m) : B.Sites→ℝ² := Sum.elim B.static (fun y => B.moving (u,y))

def packet (e:B.E) : Finset B.Sites :=
  insert (.inl (B.pin e)) ((univ.image (fun j => B.row j e)).image Sum.inr)

@[simp] lemma inl_packet {e:B.E} {v:B.A} : Sum.inl v ∈ B.packet e ↔ v=B.pin e := by simp [packet]
@[simp] lemma inr_packet {e:B.E} {v:B.R} : Sum.inr v ∈ B.packet e ↔ ∃j,B.row j e=v := by simp [packet]
@[simp] lemma row_mem_packet (e:B.E) (j:Fin 3) : Sum.inr (B.row j e)∈B.packet e :=
  (B.inr_packet).mpr ⟨j,rfl⟩

theorem pts_inj (c:Fin m) : Function.Injective (B.pts c) := by
  rintro (u|u) (v|v) h
  · exact congrArg _ (B.static.injective h)
  · exact (B.disjoint c v u h.symm).elim
  · exact (B.disjoint c u v h).elim
  · exact congrArg _ (congrArg Prod.snd (B.moving.injective h))

theorem packet_inj : Function.Injective B.packet := by
  intro e f he
  apply B.triple_inj
  ext r
  have h (i:B.E) : r∈univ.image (fun j => B.row j i) ↔ Sum.inr r∈B.packet i := by simp
  calc
    _ ↔ Sum.inr r∈B.packet e := h e
    _ ↔ Sum.inr r∈B.packet f := by rw [he]
    _ ↔ _ := (h f).symm

@[simp] theorem packet_four (e:B.E) : (B.packet e).card=4 := by
  rw [packet,card_insert_of_notMem (by simp),card_image_of_injective _ Sum.inr_injective,
    card_image_of_injective _ (B.row_inj e)]
  rfl

lemma pts_mem (c:Fin m) (v:B.Sites) : B.pts c v ∈ B.host := by
  cases v with
  | inl a => exact B.old_in a
  | inr r => exact B.new_in c r

lemma packet_line (c:Fin m) (e:B.E) : Collinear ℝ (((B.packet e).image (B.pts c)):Set ℝ²) := by
  apply (B.line c e).subset
  intro z hz; obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
  cases a with
  | inl y => exact Or.inl (congrArg _ (B.inl_packet.mp ha))
  | inr r => obtain ⟨j,rfl⟩ := B.inr_packet.mp ha; exact Or.inr ⟨j,rfl⟩

/-- Any two drawn sites of a quartet give its entire exact trace inside the finite catalogue.
This holds for every single copy, including later chosen faithful specializations. -/
theorem packet_trace (c:Fin m) (e:B.E) {u v:B.Sites} (hu : u∈B.packet e) (hv:v∈B.packet e)
    (hn:u≠v) (z:B.Sites) : z∈B.packet e ↔
    hom (B.pts c z) ⬝ᵥ hom (B.pts c u) ⨯₃ hom (B.pts c v)=0 := by
  have iz := B.pts_inj c
  have tr := real_trace B.cap ((B.packet e).image (B.pts c))
    (by intro p hp; obtain ⟨w,_,rfl⟩ := mem_image.mp hp; exact B.pts_mem c w)
    (by rw [card_image_of_injective _ iz,B.packet_four]) (B.packet_line c e)
    (mem_image_of_mem (B.pts c) hu) (mem_image_of_mem (B.pts c) hv) (iz.ne hn) (B.pts_mem c z)
  refine ⟨fun hz => tr.mpr (mem_image_of_mem _ hz),fun hz => ?_⟩
  obtain ⟨w,hw,hwz⟩ := mem_image.mp (tr.mp hz); exact iz hwz ▸ hw

theorem site_bound : Fintype.card B.Sites ≤ 2*n := by
  rw [Fintype.card_sum]; linarith [B.anchors_le,B.rows_le]

theorem scale_bound (hn:0<n) : n ≤ (2*(9*K))*Fintype.card B.R := by
  have hsize : Fintype.card B.E ≤ Fintype.card B.R * Fintype.card B.R := by
    simpa only [Fintype.card_prod] using Fintype.card_le_of_injective _ (B.pair 0 1 (by decide))
  apply Nat.le_of_mul_le_mul_right (a:=n) _ hn
  calc
    n*n = n^2 := by ring
    _ ≤ _ := B.hot
    _ ≤ (2*(9*K))*(Fintype.card B.R*Fintype.card B.R) := Nat.mul_le_mul_left _ hsize
    _ ≤ (2*(9*K))*(Fintype.card B.R*n) := by gcongr; exact B.rows_le
    _ = _ := by ring

/-- Real-patch coordinates and directional area (same sign and term order as
`RealPatch24.bracket`). -/
def coords (c:Fin m) (v:B.Sites) : ℝ×ℝ := (B.pts c v 0,B.pts c v 1)
def area (p q r : ℝ×ℝ) := (q.1-p.1)*(r.2-p.2)-(r.1-p.1)*(q.2-p.2)

theorem real_packet (c:Fin m) (F:Finset B.E) :
    Function.Injective (B.coords c) ∧ Set.InjOn B.packet F ∧
    ∀e∈F,(B.packet e).card = 4 ∧ (∀j,Sum.inr (B.row j e)∈B.packet e) ∧
      ∀v∈B.packet e,∀w∈B.packet e,v≠w → ∀z,z∈B.packet e ↔ area (B.coords c v) (B.coords c w) (B.coords c z)=0 := by
  classical
  refine ⟨?_,B.packet_inj.injOn,fun e he => ⟨B.packet_four e, B.row_mem_packet e,?_⟩⟩
  · intro u v eq; apply B.pts_inj c; apply PiLp.ext; intro i; fin_cases i
    · exact congrArg Prod.fst eq
    · exact congrArg Prod.snd eq
  · intro v hv w hw hn z
    refine (B.packet_trace c e hv hw hn z).trans ?_
    have heq : hom (B.pts c z) ⬝ᵥ hom (B.pts c v) ⨯₃ hom (B.pts c w) = area (B.coords c v) (B.coords c w) (B.coords c z) := by
      simp [hom,coords,area,dotProduct,cross_apply,Fin.sum_univ_succ]; ring
    rw [heq]

theorem real_static_pair (F:Finset B.E) (j:Fin 3) :
    Set.InjOn (fun e => (B.pin e,(Sum.inr (B.row j e) : B.Sites))) F := by
  intro e _ f _ h; apply B.static_pair j
  exact Prod.ext (congrArg (Prod.fst (β:=B.Sites)) h) (Sum.inr.inj (congrArg (Prod.snd (α:=B.A)) h))

end Panel

/-- Pre-germ data on one sequence of templates. -/
structure Family (K : ℕ) where
  n : ℕ → ℕ
  m : ℕ → ℕ
  scale : ∀i,i+1≤n i
  copies : ∀i,i+1 ≤ m i
  scene : ∀i, Panel K (n i) (m i)

/-- Logical external bound needed by the carrier and the function-field sieve reductions.
It suffices to forbid one arbitrary growing family at each fixed inverse density K. -/
theorem no_raw (flat : ∀K : ℕ, 0<K → Family K → False) (K:ℕ) (hK:0<K) :
    ∃ N : ℕ, ∀ n m, N≤n → N ≤ m → Raw K n m → False := by
  classical
  by_contra! h
  have h' (i:ℕ) : ∃n m, (4*(2*(9*K)) + (i+1) ≤ n) ∧ (4*(2*(9*K)) + (i+1) ≤ m) ∧ Nonempty (Raw K n m) := by
    obtain ⟨n,m,hn,hm,raw,_⟩ := h (4*(2*(9*K))+(i+1)); exact ⟨n,m,hn,hm,⟨raw⟩⟩
  choose n m hn hm H using h'
  exact flat K hK ⟨n,m,fun i => by have := hn i; omega,fun i => by have := hm i; omega,
    fun i => ((H i).some.panel hK (by have := hn i; omega) (by have := hm i; omega)).some⟩

namespace Family
variable (G:Family K)

abbrev Seed (i:ℕ) (u:ℕ) := seedPad (fun i => (G.scene i).chart) i u
abbrev Poly (x:∀i,(G.scene i).R) (j:Fin 3) (i:ℕ) := rowPoly (fun i => (G.scene i).chart) x j i

lemma scales : Tendsto G.n atTop atTop := tendsto_atTop_mono (fun i => (Nat.le_succ _).trans (G.scale i)) tendsto_id
lemma numbers : Tendsto G.m atTop atTop := tendsto_atTop_mono (fun i => (Nat.le_succ _).trans (G.copies i)) tendsto_id

/-- Uniform degree and cap across both indices, with the exact quantifier order of
`MotionGerm24.motion_model`. All data remain available for the actual-copy specialization. -/
theorem motion_inputs {l : Filter ℕ} (hl : l≤atTop) :
    (∀ x j i, (G.Poly x j i).totalDegree≤4) ∧
    ∀x (t:Finset ℕ), t.card=4+1 → ∀ᶠ i in l, ∀ c:Fin 3→ℂ, c≠0 →
      ∃u∈t, ∑ j,c j*eval (G.Seed i u) (G.Poly x j i) ≠0 := by
  apply uniform_cap _ _ (G.numbers.mono_left hl)
  intro i a t ht
  let B := G.scene i
  exact real_cap B.cap t ht (fun u => B.moving (u,a))
    (fun _ _ _ _ h => congrArg Prod.fst (B.moving.injective h)) (fun u _ => B.new_in u a)

/-- The cardinal parameter in the actual-patch escape theorem is all sites, not the original
scale n. Positive quadratic density forces this cardinal to diverge, too. -/
theorem site_growth {l:Filter ℕ} (hl:l≤atTop) (z:ℕ) :
    ∀ᶠ i in l, z≤Fintype.card (G.scene i).Sites := by
  filter_upwards [(G.scales.mono_left hl).eventually (eventually_ge_atTop (2*(9*K)*z+1))] with i hi
  let B := G.scene i
  have hb := B.scale_bound (by have := G.scale i; omega)
  have hs : z ≤ Fintype.card B.R := by
    by_contra! hn
    have := Nat.mul_le_mul_left (2*(9*K)) hn.le
    omega
  change z ≤ Fintype.card B.Sites
  rw [Fintype.card_sum]
  exact hs.trans (Nat.le_add_left ..)
end Family
end
end Erdos101.SceneFamily14
#print axioms Erdos101.SceneFamily14.Raw.panel
#print axioms Erdos101.SceneFamily14.no_raw
#print axioms Erdos101.SceneFamily14.Panel.packet_trace
#print axioms Erdos101.SceneFamily14.Family.motion_inputs
