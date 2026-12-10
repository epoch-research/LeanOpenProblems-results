import Submission.P773Polar
import Submission.P773Glue

/-!
# From finite marked records to dense polar slices

The input is a *joint* record: both exact horizontal identities and the
vertical congruence hold at the same two marked points. Interval completion
is done independently in the two roles, but the two defect colors are frozen
together, separately on each retained stride.
-/

namespace P773Records

open Finset
open scoped Pointwise

noncomputable section

abbrev Point := P773Glue.Point
abbrev Record := ℕ × (ℕ × ℕ)
abbrev SignedRecord := ℤ × (ℕ × ℕ)

/-- Bounded horizontals, many distinct horizontals, size, and ordinary doubling. -/
def GraphOK (X : Finset Point) (N K : ℕ) : Prop :=
  (∀ p ∈ X, |p.1| ≤ 2*(N:ℤ)) ∧ N ≤ K*(P773Glue.horizontals X).card ∧
    X.card ≤ K*N ∧ (X+X).card ≤ K*X.card

/-- Both the original points and the entire chosen section are in the same
translate family. Including the origin lets us pad signed sums by zero. -/
structure Chart (X D : Finset Point) (F : ℤ → ℝ) (L : ℕ) : Prop where
  original : X ⊆ D+(X-X)
  origin : (0 : Point) ∈ D+(X-X)
  onInterval : ∀ h : ℤ, 0 ≤ h → h ≤ (L:ℤ) → (h,F h) ∈ D+(X-X)

theorem GraphOK.nonempty {X : Finset Point} {N K : ℕ} (hx : GraphOK X N K)
    (hN : 0 < N) : X.Nonempty := by
  obtain ⟨_,hh,_,_⟩ := hx
  rcases X.eq_empty_or_nonempty with he|he
  · simp [he,P773Glue.horizontals] at hh; omega
  · exact he

/-- Complete the horizontal interval by Ruzsa covering its integer sum with
`π(X)`. Translations used for the cover have zero second coordinate; just one
additional original point is enough to include all of `X`. -/
theorem interval_chart {X : Finset Point} {L N K : ℕ} (hN : 0 < N) (hK : 2 ≤ K)
    (hL : L ≤ K*N) (hx : GraphOK X N K) :
    ∃ (F : ℤ → ℝ) (D : Finset Point), D.card ≤ K^5 ∧ Chart X D F L := by
  obtain ⟨p₀,hp₀⟩ := hx.nonempty hN
  obtain ⟨hbox,hh,_,_⟩ := hx
  let I := Icc (0:ℤ) L
  let B := P773Glue.horizontals X
  have hB : B.Nonempty := ⟨p₀.1,mem_image_of_mem Prod.fst hp₀⟩
  have hc : (I+B).card ≤ L+4*N+1 := calc
    _ ≤ (Icc (-2*(N:ℤ)) ((L:ℤ)+2*N)).card := by
      apply card_le_card
      intro z hz
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
      have := mem_Icc.mp ha; have := abs_le.mp (hbox p hp)
      apply mem_Icc.mpr; omega
    _ = _ := by rw [Int.card_Icc]; omega
  have h5 : K+5 ≤ K^3 := by
    have h4 : 4 ≤ K^2 := (by decide : 4 ≤ 2^2).trans (Nat.pow_le_pow_left hK _)
    calc K+5 ≤ 4*K := by omega
         _ ≤ K^2*K := Nat.mul_le_mul_right K h4
         _ = _ := rfl
  have hR : ((I+B).card:ℝ) ≤ ((K^4:ℕ):ℝ)*B.card := by
    exact_mod_cast (calc
      (I+B).card ≤ L+4*N+1 := hc
      _ ≤ (K+5)*N := by rw [Nat.add_mul]; omega
      _ ≤ K^3*(K*B.card) := Nat.mul_le_mul h5 hh
      _ = K^4*B.card := by ring)
  obtain ⟨H,_,hH,hcov⟩ := ruzsa_covering_add hB hR
  let u (t : ℤ) : Point := (t,0)
  let D := insert (0 : Point) (insert p₀ (H.image u))
  have hcard : D.card ≤ K^4+2 := calc
    _ ≤ ((insert p₀ (H.image u)).card+1) := card_insert_le ..
    _ ≤ (H.image u).card+1+1 := by gcongr; exact card_insert_le ..
    _ ≤ H.card+1+1 := by gcongr; exact card_image_le
    _ ≤ _ := by
      have : H.card ≤ K^4 := by exact_mod_cast hH
      omega
  have hsize : K^4+2 ≤ K^5 := by
    have h2 : 2 ≤ K^4 := (by decide : 2 ≤ 2^4).trans (Nat.pow_le_pow_left hK _)
    calc K^4+2 ≤ K^4*2 := by omega
         _ ≤ K^4*K := Nat.mul_le_mul_left _ hK
         _ = _ := rfl
  have hsec (z : ℤ) (hz : z ∈ I) : ∃ y : ℝ, (z,y) ∈ D+(X-X) := by
    obtain ⟨t,ht,v,hv,htv⟩ := mem_add.mp (hcov hz)
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    exact ⟨_,mem_add.mpr ⟨u t,mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ ht)),
      p-q,sub_mem_sub hp hq,Prod.ext htv rfl⟩⟩
  choose! F hF using hsec
  refine ⟨F,D,hcard.trans hsize,⟨?_,?_,fun h ha hb => hF h (mem_Icc.mpr ⟨ha,hb⟩)⟩⟩
  · intro p hp
    exact mem_add.mpr ⟨p₀,mem_insert_of_mem (mem_insert_self ..),p-p₀,sub_mem_sub hp hp₀,
      by abel⟩
  · exact mem_add.mpr ⟨0,mem_insert_self ..,0,(show X.Nonempty from ⟨p₀,hp₀⟩).zero_mem_sub,
      zero_add _⟩

/-- In the translated graph, the zero fiber of the fixed fourth difference
iterate supplies a menu large enough for both signs and both values of `l`. -/
def defectMenu (G : Finset Point) : Finset ℝ :=
  (P773Glue.fiber (4 • (G-G)) 0).image Prod.snd

theorem defectMenu_card {X D : Finset Point} {N K : ℕ} (hN : 0 < N) (hK : 2 ≤ K)
    (hx : GraphOK X N K) (hD : D.card ≤ K^5) :
    (defectMenu (D+(X-X))).card ≤ K^131 := by
  have hKK : K ≤ K^5 := by simpa using Nat.pow_le_pow_right (by omega : 0<K) (by decide : 1≤5)
  have hiter := P773Glue.mixed_iterate_card (a:=1) (b:=1) (K:=K^5) (U:=D)
    (G:=D+(X-X)) (hx.nonempty hN) (by simp) hD
    (hx.2.2.2.trans (Nat.mul_le_mul_right _ hKK)) (hx.2.2.1.trans (Nat.mul_le_mul_right _ hKK)) 4
  have hb := P773Glue.fiber_bound hN hx.2.1 hiter (0:ℤ)
  exact card_image_le.trans (hb.trans_eq (by rw [←pow_mul,←pow_succ]))

private theorem defectMenu_nonempty {G : Finset Point} (h0 : (0:Point) ∈ G) :
    (defectMenu G).Nonempty := by
  exact ⟨_,mem_image_of_mem Prod.snd (mem_filter.mpr
    ⟨zero_mem_nsmul (show G.Nonempty from ⟨0,h0⟩).zero_mem_sub,rfl⟩)⟩

private theorem mem_diff_of_mem {G : Finset Point} (h0 : (0:Point) ∈ G)
    {p : Point} (hp : p ∈ G) : p ∈ G-G ∧ -p ∈ G-G :=
  ⟨by simpa only [sub_zero] using sub_mem_sub hp h0,
   by simpa only [zero_sub] using sub_mem_sub h0 hp⟩

private theorem defect_four {G : Finset Point} {l : ℕ} (hl : l=1 ∨ l=2)
    (h0 : (0:Point) ∈ G) {p a b : Point} (hp : p ∈ G) (ha : a ∈ G) (hb : b ∈ G-G) :
    l • p - a + b ∈ 4 • (G-G) := by
  have hq := (mem_diff_of_mem h0 hp).1
  have hlp : l • p ∈ (G-G)+(G-G) := by
    rcases hl with rfl|rfl
    · simpa only [one_nsmul,add_zero] using add_mem_add hq (show G.Nonempty from ⟨0,h0⟩).zero_mem_sub
    · simpa only [two_nsmul] using add_mem_add hq hq
  have h4 (W : Finset Point) : (4:ℕ) • W = ((W+W)+W)+W := by
    change ((2:ℕ)+1+1) • W = _
    rw [add_nsmul,add_nsmul,two_nsmul,one_nsmul]
  rw [h4,sub_eq_add_neg (l • p)]
  exact add_mem_add (add_mem_add hlp (mem_diff_of_mem h0 ha).2) hb

/-- Membership in the minus and plus defect menus uses the *exact* horizontal
identities, not congruences or thickness in the horizontal direction. -/
theorem defects_mem {G : Finset Point} {l : ℕ} (hl : l=1 ∨ l=2)
    (h0 : (0:Point) ∈ G) {p a b : Point} (hp : p ∈ G) (ha : a ∈ G) (hb : b ∈ G) :
    (((l:ℤ)*p.1 = a.1+b.1) → (l:ℝ)*p.2-a.2-b.2 ∈ defectMenu G) ∧
    (((l:ℤ)*p.1 = a.1-b.1) → (l:ℝ)*p.2-a.2+b.2 ∈ defectMenu G) := by
  constructor
  · intro h
    have hd := defect_four hl h0 hp ha (mem_diff_of_mem h0 hb).2
    apply mem_image.mpr
    refine ⟨l • p-a+ -b,mem_filter.mpr ⟨hd,?_⟩,?_⟩
    · change l • p.1 - a.1 + -b.1 = 0
      rw [nsmul_eq_mul,h]; ring
    · change l • p.2 - a.2 + -b.2 = _
      rw [nsmul_eq_mul,sub_eq_add_neg _ b.2]
  · intro h
    have hd := defect_four hl h0 hp ha (mem_diff_of_mem h0 hb).1
    apply mem_image.mpr
    refine ⟨l • p-a+b,mem_filter.mpr ⟨hd,?_⟩,?_⟩
    · change l • p.1 - a.1 + b.1 = 0
      rw [nsmul_eq_mul,h]; ring
    · change l • p.2 - a.2 + b.2 = _
      rw [nsmul_eq_mul]

/-- A dense family of records has many dense, *distinct-pair* fibers. No
nonemptiness is needed: when the edge box is empty, all rows qualify. -/
theorem heavy_fibers {α β : Type*} [DecidableEq α] [DecidableEq β]
    {A : Finset α} {B : Finset β} {R : Finset (α × β)} {K : ℕ}
    (hK : 0 < K) (hR : R ⊆ A ×ˢ B) (hm : A.card*B.card ≤ K*R.card) :
    ∃ S ⊆ A, A.card ≤ (2*K)*S.card ∧
      ∀ a ∈ S, B.card ≤ (2*K)*(B.filter fun b => (a,b) ∈ R).card := by
  let row (a : α) := B.filter fun b => (a,b) ∈ R
  let S := A.filter (fun a => B.card ≤ (2*K)*(row a).card)
  refine ⟨S,filter_subset ..,?_,fun a ha => (mem_filter.mp ha).2⟩
  by_cases he : B.card=0
  · have hs : S=A := by simp [S,he]
    rw [hs]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hr : R.card ≤ ∑ a ∈ A, (row a).card := calc
    _ ≤ (A.biUnion fun a => (row a).image (Prod.mk a)).card := by
      apply card_le_card
      rintro ⟨a,b⟩ hab
      obtain ⟨ha,hb⟩ := mem_product.mp (hR hab)
      exact mem_biUnion.mpr ⟨a,ha,mem_image_of_mem _ (mem_filter.mpr ⟨hb,hab⟩)⟩
    _ ≤ _ := card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))
  have hmass : 2*K*(∑ a ∈ A, (row a).card) ≤ A.card*B.card + S.card*(2*K*B.card) := calc
    _ = ∑ a ∈ A, 2*K*(row a).card := mul_sum ..
    _ ≤ ∑ a ∈ A, (B.card + if B.card ≤ 2*K*(row a).card then 2*K*B.card else 0) := by
      apply sum_le_sum; intro a _
      have h := Nat.mul_le_mul_left (2*K) (card_filter_le B (fun b => (a,b)∈R))
      change _*(row a).card ≤ _ at h
      split_ifs <;> omega
    _ = _ := by rw [sum_add_distrib,←sum_filter]; simp [S]
  have hh : 2*(A.card*B.card) ≤ 2*K*(∑ a ∈ A, (row a).card) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (hm.trans (Nat.mul_le_mul_left _ hr))
  rw [show S.card*(2*K*B.card) = (2*K*S.card)*B.card by ring] at hmass
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero he); omega

/-- A record is an actual ordered edge, so the size of its fiber counts
*distinct* pairs, not witnesses or multiplicities. -/
def InBox (M T : ℕ) (r : Record) : Prop :=
  1 ≤ r.1 ∧ r.1 ≤ T ∧ 1 ≤ r.2.2 ∧ r.2.2 < r.2.1 ∧ r.2.1 ≤ M

/-- The exact identities use integer squares and integer subtraction. Only
the joint vertical test uses real squares. -/
def SignedMarked (l : ℕ) (X Y : Finset Point) (w : ℝ) (r : SignedRecord) : Prop :=
  ∃ p ∈ X, ∃ p' ∈ Y,
    (l:ℤ)*p.1 = r.1*((r.2.1:ℤ)^2+(r.2.2:ℤ)^2) ∧
    (l:ℤ)*p'.1 = r.1*((r.2.1:ℤ)^2-(r.2.2:ℤ)^2) ∧
    P773Glue.ZNear (((r.2.1:ℝ)^2-(r.2.2:ℝ)^2)*p.2 - ((r.2.1:ℝ)^2+(r.2.2:ℝ)^2)*p'.2) w

/-- Positive-stride specialization of the signed joint record. -/
def Marked (l : ℕ) (X Y : Finset Point) (w : ℝ) (r : Record) : Prop :=
  SignedMarked l X Y w ((r.1:ℤ),r.2)

theorem Marked.mono {l : ℕ} {X Y : Finset Point} {w w' : ℝ} {r : Record}
    (h : Marked l X Y w r) (hle : w ≤ w') : Marked l X Y w' r := by
  obtain ⟨p,hp,q,hq,h₁,h₂,hn⟩ := h; exact ⟨p,hp,q,hq,h₁,h₂,hn.mono hle⟩

/-- Restriction of an integer chart to the square arguments on a stride. -/
def squareRole (F : ℤ → ℝ) (s z : ℕ) : ℝ := F ((s:ℤ)*(z:ℤ)^2)

private def squarePoint (F : ℤ → ℝ) (s z : ℕ) : Point := ((s:ℤ)*(z:ℤ)^2, squareRole F s z)

private theorem squarePoint_mem {X D : Finset Point} {F : ℤ → ℝ} {s z T M : ℕ}
    (hc : Chart X D F (T*M^2)) (hs : s ≤ T) (hz : z ≤ M) : squarePoint F s z ∈ D+(X-X) := by
  apply hc.onInterval _ (by positivity)
  exact_mod_cast Nat.mul_le_mul hs (Nat.pow_le_pow_left hz 2)

private theorem colored_record {l s x y T M : ℕ} (hl : l=1 ∨ l=2)
    {X Y D D' : Finset Point} {F F' : ℤ → ℝ} (hc : Chart X D F (T*M^2))
    (hc' : Chart Y D' F' (T*M^2)) (hs : s ≤ T) (hx : x ≤ M) (hy : y ≤ M) {w : ℝ}
    (hr : Marked l X Y w (s,x,y)) :
    ∃ c ∈ defectMenu (D+(X-X)), ∃ c' ∈ defectMenu (D'+(Y-Y)),
      P773Polar.ZNear (P773Polar.polarPhase (squareRole F s) (squareRole F' s) c c' x y) (l*w) := by
  obtain ⟨p,hp,q,hq,h₁,h₂,hn⟩ := hr
  have h₁' := (defects_mem hl hc.origin (hc.original hp) (squarePoint_mem hc hs hx)
    (squarePoint_mem hc hs hy)).1 (h₁.trans (by dsimp [squarePoint]; ring))
  have h₂' := (defects_mem hl hc'.origin (hc'.original hq) (squarePoint_mem hc' hs hx)
    (squarePoint_mem hc' hs hy)).2 (h₂.trans (by dsimp [squarePoint]; ring))
  refine ⟨_,h₁',_,h₂',?_⟩
  change P773Glue.ZNear _ _
  convert hn.natMul l using 1
  dsimp only [P773Polar.polarPhase,squarePoint]; ring

/-- The per-stride conclusion is in the input format of
`P773Polar.dense_polar_slice_1024`. -/
def PolarSlice (M : ℕ) (F F' : ℤ → ℝ) (s B : ℕ) (w : ℝ) : Prop :=
  ∃ c c' : ℝ, ∃ E ⊆ Icc 1 M ×ˢ Icc 1 M, M^2 ≤ B*E.card ∧
    ∀ x y : ℕ, (x,y) ∈ E →
      P773Polar.ZNear (P773Polar.polarPhase (squareRole F s) (squareRole F' s) c c' x y) w

/-- Direct application of the compiled polar-slice theorem; in particular
`F,F'` here are the same global functions supplied by the record bridge. -/
theorem PolarSlice.fit {M K s : ℕ} {F F' : ℤ → ℝ} {w : ℝ} (h : PolarSlice M F F' s K w)
    (hK : 2≤K) (hM : K^1024≤M) (hw : 0≤w) (hsmall : (K:ℝ)^1024*(M:ℝ)^4*w ≤ 1/10) :
    ∃ J ⊆ Icc 1 M, M ≤ K^1024*J.card ∧ (∀ k ∈ J, M ≤ K^1024*k) ∧
      ∃ D : ℤ, 1 ≤ D ∧ D ≤ (K:ℤ)^1024 ∧
        P773Polar.PolarFit (squareRole F s) J D ((K:ℝ)^1024*w) ∧
        P773Polar.PolarFit (squareRole F' s) J D ((K:ℝ)^1024*w) := by
  obtain ⟨c,c',E,hE,hd,hp⟩ := h
  exact P773Polar.dense_polar_slice_1024 hK hM _ _ c c' w E hE hd hw hsmall hp

/-- Output with one common exponent. Both original graphs are retained and
the sections are chosen *once*, before the stride and edge pigeonholes. -/
def PolarFamily (X Y : Finset Point) (M N T K C : ℕ) : Prop :=
  ∃ F F' : ℤ → ℝ, ∃ D D' : Finset Point,
    D.card ≤ K^C ∧ D'.card ≤ K^C ∧ Chart X D F (T*M^2) ∧ Chart Y D' F' (T*M^2) ∧
    ∃ S ⊆ Icc 1 T, T ≤ K^C*S.card ∧ ∀ s ∈ S,
      PolarSlice M F F' s (K^C) ((K:ℝ)^C*(M:ℝ)^2/N)

set_option exponentiation.threshold 1024 in
/-- Finite, explicit-exponent record-to-polar bridge. Positivity of `N` is
necessary to cover even horizontal zero; there is no lower bound on `M` or `T`. -/
theorem records_to_polar_264 {l M N T K : ℕ} (hl : l=1 ∨ l=2) (hN : 0<N) (hK : 2≤K)
    (hfit : T*M^2 ≤ K*N) {R : Finset Record} (hbox : ∀ r ∈ R, InBox M T r)
    (hdens : T*M^2 ≤ K*R.card) {X Y : Finset Point} (hx : GraphOK X N K) (hy : GraphOK Y N K)
    (hmark : ∀ r ∈ R, Marked l X Y ((K:ℝ)*(M:ℝ)^2/N) r) : PolarFamily X Y M N T K 264 := by
  obtain ⟨F,D,hD,hc⟩ := interval_chart hN hK hfit hx
  obtain ⟨F',D',hD',hc'⟩ := interval_chart hN hK hfit hy
  let B := Icc 1 M ×ˢ Icc 1 M
  have hB : B.card=M^2 := by simp [B,pow_two]
  have hR : R ⊆ Icc 1 T ×ˢ B := by
    intro r hr
    obtain ⟨hst,hs,hy,hxy,hx⟩ := hbox r hr
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨hst,hs⟩,mem_product.mpr
      ⟨mem_Icc.mpr ⟨by omega,hx⟩,mem_Icc.mpr ⟨hy,by omega⟩⟩⟩
  have hkp : 0<K := by omega
  obtain ⟨S,hS,hs,hheavy⟩ := heavy_fibers hkp hR (by simpa only [hB,Nat.card_Icc,Nat.add_sub_cancel] using hdens)
  have hK2 : 2*K ≤ K^2 := (Nat.mul_le_mul_right K hK).trans_eq (pow_two K).symm
  have hsmall := Nat.pow_le_pow_right hkp (by decide : 2≤264)
  have hDsmall := Nat.pow_le_pow_right hkp (by decide : 5≤264)
  refine ⟨F,F',D,D',hD.trans hDsmall,hD'.trans hDsmall,hc,hc',S,hS,?_,?_⟩
  · exact (show T ≤ (2*K)*S.card by simpa using hs).trans (Nat.mul_le_mul_right _ (hK2.trans hsmall))
  intro s hsm
  let A := B.filter (fun e => (s,e) ∈ R)
  let U := defectMenu (D+(X-X)) ×ˢ defectMenu (D'+(Y-Y))
  let w := (K:ℝ)*(M:ℝ)^2/N
  have hU : U.card ≤ K^262 := calc
    U.card ≤ K^131*K^131 := by
      simp only [U,card_product]
      exact Nat.mul_le_mul (defectMenu_card hN hK hx hD) (defectMenu_card hN hK hy hD')
    _ = _ := (pow_add K 131 131).symm
  have color (e : ℕ × ℕ) (he : e ∈ A) : ∃ u ∈ U,
      P773Polar.ZNear (P773Polar.polarPhase (squareRole F s) (squareRole F' s) u.1 u.2 e.1 e.2) (l*w) := by
    obtain ⟨hb,hr⟩ := mem_filter.mp he
    obtain ⟨ha,hb⟩ := mem_product.mp hb
    obtain ⟨c,hm,c',hm',hp⟩ := colored_record hl hc hc' (mem_Icc.mp (hS hsm)).2
      (mem_Icc.mp ha).2 (mem_Icc.mp hb).2 (hmark (s,e) hr)
    exact ⟨(c,c'),mem_product.mpr ⟨hm,hm'⟩,hp⟩
  choose! f hf hf' using color
  obtain ⟨u,_,E,hEA,hcol,hconst⟩ := P773Glue.popular (f:=f) (A:=A) (U:=U)
    (nonempty_product.mpr ⟨defectMenu_nonempty hc.origin,defectMenu_nonempty hc'.origin⟩) hf
  refine ⟨u.1,u.2,E,hEA.trans (filter_subset ..),?_,?_⟩
  · calc M^2 = B.card := hB.symm
         _ ≤ (2*K)*A.card := hheavy s hsm
         _ ≤ (2*K)*(U.card*E.card) := Nat.mul_le_mul_left _ hcol
         _ ≤ K^2*(K^262*E.card) := Nat.mul_le_mul hK2 (Nat.mul_le_mul_right _ hU)
         _ = K^264*E.card := by rw [←Nat.mul_assoc,←pow_add]
  · intro x y he
    have hp := hf' (x,y) (hEA he)
    rw [hconst (x,y) he] at hp
    change P773Glue.ZNear _ _ at hp ⊢
    apply hp.mono
    have hlK : l ≤ K := by rcases hl with rfl|rfl <;> omega
    have hcoeff : (l:ℝ)*K ≤ (K:ℝ)^264 := by
      exact_mod_cast ((Nat.mul_le_mul_right K hlK).trans_eq (pow_two K).symm).trans hsmall
    calc (l:ℝ)*w = ((l:ℝ)*K)*(M:ℝ)^2/N := by dsimp [w]; ring
         _ ≤ _ := by gcongr

/-- Fixed-exponent form independent of the parameters and of both graphs. -/
theorem records_to_polar : ∃ C : ℕ, ∀ {l M N T K : ℕ}, (l=1 ∨ l=2) → 0<N → 2≤K →
    T*M^2 ≤ K*N → ∀ {R : Finset Record}, (∀ r ∈ R, InBox M T r) → T*M^2 ≤ K*R.card →
    ∀ {X Y : Finset Point}, GraphOK X N K → GraphOK Y N K →
    (∀ r ∈ R, Marked l X Y ((K:ℝ)*(M:ℝ)^2/N) r) → PolarFamily X Y M N T K C := by
  refine ⟨264,?_⟩
  intro l M N T K hl hN hK hfit R hbox hdens X Y hx hy hmark
  exact records_to_polar_264 hl hN hK hfit hbox hdens hx hy hmark

/-- The omission of `0 < N` cannot literally be allowed: for `N=0` the
size input forces `X=∅`, and no offset menu can cover `0`. -/
theorem no_family_at_zero {X Y : Finset Point} {M T K C : ℕ} (hx : GraphOK X 0 K) :
    ¬ PolarFamily X Y M 0 T K C := by
  rintro ⟨F,_,D,_,_,_,hc,_⟩
  have he : X=∅ := card_eq_zero.mp (by simpa using hx.2.2.1)
  have hh := hc.onInterval 0 le_rfl (Nat.cast_nonneg _)
  simp [he] at hh

/-- Exact all-natural-scales characterization under the stated record inputs. -/
theorem records_to_polar_iff {l M N T K : ℕ} (hl : l=1 ∨ l=2) (hK : 2≤K)
    (hfit : T*M^2 ≤ K*N) {R : Finset Record} (hbox : ∀ r ∈ R, InBox M T r)
    (hdens : T*M^2 ≤ K*R.card) {X Y : Finset Point} (hx : GraphOK X N K) (hy : GraphOK Y N K)
    (hmark : ∀ r ∈ R, Marked l X Y ((K:ℝ)*(M:ℝ)^2/N) r) : PolarFamily X Y M N T K 264 ↔ 0<N := by
  refine ⟨?_,fun hN => records_to_polar_264 hl hN hK hfit hbox hdens hx hy hmark⟩
  intro h; by_contra! hN
  obtain rfl := Nat.eq_zero_of_le_zero hN
  exact no_family_at_zero hx h

/-- With `R=X=Y=∅, M=N=T=0, K=2, l=1`, all the record hypotheses hold. -/
theorem zero_counterexample :
    GraphOK ∅ 0 2 ∧ (∀ r ∈ (∅ : Finset Record), InBox 0 0 r ∧ Marked 1 ∅ ∅ 0 r) ∧
    (0:ℕ)*0^2 ≤ 2*0 ∧ (0:ℕ)*0^2 ≤ 2*(∅ : Finset Record).card ∧
    ∀ C : ℕ, ¬ PolarFamily ∅ ∅ 0 0 0 2 C := by
  have hx : GraphOK ∅ 0 2 := by simp [GraphOK]
  exact ⟨hx,by simp,by decide,by decide,fun _ => no_family_at_zero hx⟩

#print axioms records_to_polar
#print axioms zero_counterexample

/- Rows with genuinely signed integer strides -/

/-- The same orientation is used for an entire chosen subfamily and for both
roles. Only the horizontal coordinate is reflected. -/
def orientInt : Bool → (ℤ ≃+ ℤ)
  | false => AddEquiv.refl ℤ
  | true => AddEquiv.neg ℤ

def orientPoint (b : Bool) : Point ≃+ Point := (orientInt b).prodCongr (AddEquiv.refl ℝ)

def orientGraph (b : Bool) (X : Finset Point) : Finset Point := X.image (orientPoint b)

theorem orientGraph_false (X : Finset Point) : orientGraph false X = X := by
  change X.image id = X; simp

theorem orientGraph_true (X : Finset Point) :
    orientGraph true X = X.image (fun p => (-p.1,p.2)) := rfl

theorem orientGraph_card (b : Bool) (X : Finset Point) : (orientGraph b X).card = X.card :=
  card_image_of_injective _ (orientPoint b).injective

theorem orientGraph_add (b : Bool) (X Y : Finset Point) :
    orientGraph b (X+Y) = orientGraph b X + orientGraph b Y := image_add (orientPoint b)

theorem orientGraph_sub (b : Bool) (X Y : Finset Point) :
    orientGraph b (X-Y) = orientGraph b X - orientGraph b Y := by
  exact image_image₂_distrib (fun p q => map_sub (orientPoint b) p q)

theorem orientGraph_twice (b : Bool) (X : Finset Point) : orientGraph b (orientGraph b X) = X := by
  have he : (orientPoint b) ∘ (orientPoint b) = id := by
    funext p; cases b
    · rfl
    · exact Prod.ext (neg_neg p.1) rfl
  simp [orientGraph,image_image,he]

theorem horizontals_orient_card (b : Bool) (X : Finset Point) :
    (P773Glue.horizontals (orientGraph b X)).card = (P773Glue.horizontals X).card := by
  have he : P773Glue.horizontals (orientGraph b X) = (P773Glue.horizontals X).image (orientInt b) := by
    simp only [P773Glue.horizontals,orientGraph,image_image]; rfl
  exact he ▸ card_image_of_injective _ (orientInt b).injective

theorem GraphOK.orient {N K : ℕ} {X : Finset Point} (hx : GraphOK X N K) (b : Bool) :
    GraphOK (orientGraph b X) N K := by
  refine ⟨?_,?_,?_,?_⟩
  · intro q hq; obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    cases b
    · exact hx.1 p hp
    · change |-p.1| ≤ _; rw [abs_neg]; exact hx.1 p hp
  · rw [horizontals_orient_card]; exact hx.2.1
  · rw [orientGraph_card]; exact hx.2.2.1
  · rw [←orientGraph_add,orientGraph_card,orientGraph_card]; exact hx.2.2.2

theorem GraphOK.mono {N K J : ℕ} {X : Finset Point} (hx : GraphOK X N K) (h : K≤J) :
    GraphOK X N J := ⟨hx.1,hx.2.1.trans (Nat.mul_le_mul_right _ h),
      hx.2.2.1.trans (Nat.mul_le_mul_right _ h),hx.2.2.2.trans (Nat.mul_le_mul_right _ h)⟩

/-- Pull a section in an oriented chart back to actual points over the
original signed interval. The offset cardinality is unchanged. -/
theorem Chart.unorient {X D : Finset Point} {b : Bool} {F : ℤ → ℝ} {L : ℕ}
    (hc : Chart (orientGraph b X) D F L) (h : ℤ) (h0 : 0 ≤ h) (hL : h ≤ (L:ℤ)) :
    (orientInt b h,F h) ∈ orientGraph b D + (X-X) := by
  have hm := mem_image_of_mem (orientPoint b) (hc.onInterval h h0 hL)
  change (orientInt b h,F h) ∈ orientGraph b (D + (orientGraph b X - orientGraph b X)) at hm
  rwa [orientGraph_add,orientGraph_sub,orientGraph_twice] at hm

/-- A strip on a reflected chart transfers at exactly the same width, with
the reflected slope and the *same* offset, back to the original horizontals. -/
theorem strip_orient (b : Bool) (X : Finset Point) (σ lam w : ℝ) :
    P773Glue.strip (orientGraph b X) σ lam w = orientGraph b (P773Glue.strip X (if b then -σ else σ) lam w) := by
  classical
  unfold P773Glue.strip orientGraph
  rw [filter_image]
  congr 1
  apply filter_congr
  intro p _
  cases b
  · rfl
  · change P773Glue.ZNear (p.2-σ*((-p.1:ℤ):ℝ)-lam) w ↔ P773Glue.ZNear (p.2- -σ*(p.1:ℝ)-lam) w
    rw [Int.cast_neg,mul_neg,neg_mul]

theorem strip_orient_card (b : Bool) (X : Finset Point) (σ lam w : ℝ) :
    (P773Glue.horizontals (P773Glue.strip (orientGraph b X) σ lam w)).card =
    (P773Glue.horizontals (P773Glue.strip X (if b then -σ else σ) lam w)).card := by
  rw [strip_orient,horizontals_orient_card]

/-- Converting the stride to `natAbs` is injective *on a fixed sign*. -/
def normalize (r : SignedRecord) : Record := (r.1.natAbs,r.2)

def SignedInBox (M T : ℕ) (r : SignedRecord) : Prop :=
  r.1 ≠ 0 ∧ |r.1| ≤ (T:ℤ) ∧ 1 ≤ r.2.2 ∧ r.2.2 < r.2.1 ∧ r.2.1 ≤ M

private theorem orient_sign (t : ℤ) : orientInt (decide (t<0)) t = (t.natAbs:ℤ) := by
  rw [Int.natCast_natAbs]; by_cases ht : t<0
  · rw [decide_eq_true ht]; exact (abs_of_neg ht).symm
  · rw [decide_eq_false ht]; exact (abs_of_nonneg (le_of_not_gt ht)).symm

private theorem orient_eq {a z t v : ℤ} (h : a*z=t*v) (b : Bool) :
    a*orientInt b z = orientInt b t*v := by
  cases b
  · exact h
  · change a*(-z)=(-t)*v; rw [mul_neg,neg_mul,h]

private theorem oriented_mark {b : Bool} {r : SignedRecord} {l : ℕ} {X Y : Finset Point} {w : ℝ}
    (hs : orientInt b r.1 = (r.1.natAbs:ℤ)) (hr : SignedMarked l X Y w r) :
    Marked l (orientGraph b X) (orientGraph b Y) w (normalize r) := by
  obtain ⟨p,hp,q,hq,h₁,h₂,hn⟩ := hr
  exact ⟨orientPoint b p,mem_image_of_mem _ hp,orientPoint b q,mem_image_of_mem _ hq,
    (orient_eq h₁ b).trans (congrArg (·*_) hs), (orient_eq h₂ b).trans (congrArg (·*_) hs), hn⟩

/-- Select one common sign at a factor of two. The normalized records still
count distinct `(s,x,y)`; there is no independent sign choice per chart. -/
theorem orient_records {R : Finset SignedRecord} {M T l : ℕ} {X Y : Finset Point} {w : ℝ}
    (hbox : ∀ r ∈ R, SignedInBox M T r) (hmark : ∀ r ∈ R, SignedMarked l X Y w r) :
    ∃ (b : Bool) (U : Finset Record), R.card ≤ 2*U.card ∧
      (∀ r ∈ U, InBox M T r) ∧ ∀ r ∈ U, Marked l (orientGraph b X) (orientGraph b Y) w r := by
  obtain ⟨b,_,A,hAR,hhalf,hs⟩ := P773Glue.popular (A:=R) (U:=univ) univ_nonempty
    (fun r => decide (r.1<0)) (fun _ _ => mem_univ _)
  have hsign (r : SignedRecord) (hr : r ∈ A) : orientInt b r.1 = (r.1.natAbs:ℤ) := by
    rw [←hs r hr]; exact orient_sign _
  have hcard : (A.image normalize).card=A.card := by
    apply card_image_of_injOn
    intro r hr u hu he
    have h₁ : r.1.natAbs=u.1.natAbs := congrArg Prod.fst he
    have h₂ : r.2=u.2 := congrArg (fun v : Record => v.2) he
    apply Prod.ext _ h₂
    apply (orientInt b).injective
    rw [hsign r hr,hsign u hu,h₁]
  refine ⟨b,A.image normalize,by simpa only [hcard,card_univ,Fintype.card_bool] using hhalf,?_,?_⟩
  · intro r hr; obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
    obtain ⟨hn,hT,hy,hxy,hx⟩ := hbox u (hAR hu)
    exact ⟨Int.natAbs_pos.mpr hn,by exact_mod_cast (Int.natCast_natAbs u.1 ▸ hT : (u.1.natAbs:ℤ) ≤ T),hy,hxy,hx⟩
  · intro r hr; obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
    exact oriented_mark (hsign u hu) (hmark u (hAR hu))

/-- Signed-integer version of the bridge, with the sign loss absorbed in a
single exponent. In the negative branch `strip_orient_card` can be used at
the end of gluing to return to the original graph. -/
theorem signed_records_to_polar_528 {l M N T K : ℕ} (hl : l=1 ∨ l=2) (hN : 0<N) (hK : 2≤K)
    (hfit : T*M^2 ≤ K*N) {R : Finset SignedRecord} (hbox : ∀ r ∈ R, SignedInBox M T r)
    (hdens : T*M^2 ≤ K*R.card) {X Y : Finset Point} (hx : GraphOK X N K) (hy : GraphOK Y N K)
    (hmark : ∀ r ∈ R, SignedMarked l X Y ((K:ℝ)*(M:ℝ)^2/N) r) :
    ∃ b : Bool, PolarFamily (orientGraph b X) (orientGraph b Y) M N T K 528 := by
  obtain ⟨b,U,hhalf,hu,hm⟩ := orient_records hbox hmark
  have hKK : K ≤ K^2 := by simpa using Nat.pow_le_pow_right (by omega : 0<K) (by decide : 1≤2)
  have hd : T*M^2 ≤ K^2*U.card := calc
    _ ≤ K*R.card := hdens
    _ ≤ K*(2*U.card) := Nat.mul_le_mul_left _ hhalf
    _ ≤ K*(K*U.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK)
    _ = _ := by ring
  have h := records_to_polar_264 hl hN (hK.trans hKK) (hfit.trans (Nat.mul_le_mul_right _ hKK))
    hu hd ((hx.orient b).mono hKK) ((hy.orient b).mono hKK) (fun r hr => (hm r hr).mono (by gcongr))
  exact ⟨b,by simpa only [PolarFamily,Nat.cast_pow,←pow_mul,Nat.reduceMul] using h⟩

#print axioms signed_records_to_polar_528
#print axioms strip_orient_card

/- Native `(t,m,n)` input, including the product-leg chart. -/

def legScale (productLeg : Bool) : ℕ := if productLeg then 2 else 1

def hypLength (e : ℕ × ℕ) : ℕ := e.1^2+e.2^2

def legLength (productLeg : Bool) (e : ℕ × ℕ) : ℕ :=
  if productLeg then 2*e.1*e.2 else e.1^2-e.2^2

def legChart (productLeg : Bool) (r : SignedRecord) : SignedRecord :=
  if productLeg then (r.1,r.2.1+r.2.2,r.2.1-r.2.2) else r

/-- Actual marks at `qt,ut`, sharing a frequency `θ` which is allowed to
vary with the entire signed record. -/
def NativeMarked (productLeg : Bool) (X Y : Finset Point) (δ : ℝ) (r : SignedRecord) : Prop :=
  ∃ p ∈ X, ∃ p' ∈ Y, p.1 = r.1*(hypLength r.2:ℤ) ∧ p'.1 = r.1*(legLength productLeg r.2:ℤ) ∧
    ∃ θ : ℝ, P773Glue.ZNear (p.2-(hypLength r.2:ℝ)*θ) δ ∧
      P773Glue.ZNear (p'.2-(legLength productLeg r.2:ℝ)*θ) δ

private theorem legChart_ids (b : Bool) (r : SignedRecord) (hy : r.2.2≤r.2.1) :
    (((legChart b r).2.1:ℤ)^2+((legChart b r).2.2:ℤ)^2 = (legScale b:ℤ)*(hypLength r.2:ℤ)) ∧
    (((legChart b r).2.1:ℤ)^2-((legChart b r).2.2:ℤ)^2 = (legScale b:ℤ)*(legLength b r.2:ℤ)) := by
  cases b <;> simp [legChart,legScale,hypLength,legLength,Nat.cast_sub hy,Nat.cast_sub (Nat.pow_le_pow_left hy 2)]
  constructor <;> ring

private theorem legChart_box (b : Bool) {M T : ℕ} {r : SignedRecord} (hr : SignedInBox M T r) :
    SignedInBox (2*M) T (legChart b r) := by
  obtain ⟨hn,hT,hy,hxy,hx⟩ := hr
  cases b <;> simp only [legChart,Bool.false_eq_true,ite_true,ite_false,SignedInBox] <;>
    exact ⟨hn,hT,by omega,by omega,by omega⟩

private theorem legChart_card {M T : ℕ} {R : Finset SignedRecord} (b : Bool)
    (hbox : ∀ r ∈ R, SignedInBox M T r) : (R.image (legChart b)).card = R.card := by
  apply card_image_of_injOn
  intro r hr u hu he
  cases b
  · exact he
  · have h₀ := congrArg (fun v : SignedRecord => v.1) he
    change r.1=u.1 at h₀
    have h₁ : r.2.1+r.2.2=u.2.1+u.2.2 := congrArg (fun v : SignedRecord => v.2.1) he
    have h₂ : r.2.1-r.2.2=u.2.1-u.2.2 := congrArg (fun v : SignedRecord => v.2.2) he
    have hr' := (hbox r hr).2.2.2.1; have hu' := (hbox u hu).2.2.2.1
    exact Prod.ext h₀ (Prod.ext (by omega) (by omega))

/-- The `θ` terms cancel exactly after integer scaling. The sum of error
coefficients is `(x²-y²)+(x²+y²)=2x²`, including for `l=2`. -/
theorem NativeMarked.toSigned {b : Bool} {r : SignedRecord} {X Y : Finset Point} {δ : ℝ}
    (h : NativeMarked b X Y δ r) (hy : r.2.2≤r.2.1) :
    SignedMarked (legScale b) X Y (2*((legChart b r).2.1:ℝ)^2*δ) (legChart b r) := by
  obtain ⟨p,hp,p',hp',he,he',θ,hn,hn'⟩ := h
  obtain ⟨hq,hu⟩ := legChart_ids b r hy
  have ht : (legChart b r).1=r.1 := by cases b <;> rfl
  refine ⟨p,hp,p',hp',by rw [ht,hq,he]; ring,by rw [ht,hu,he']; ring,?_⟩
  have hq' : ((legChart b r).2.1:ℝ)^2+((legChart b r).2.2:ℝ)^2 = (legScale b:ℝ)*(hypLength r.2:ℝ) :=
    by exact_mod_cast hq
  have hu' : ((legChart b r).2.1:ℝ)^2-((legChart b r).2.2:ℝ)^2 = (legScale b:ℝ)*(legLength b r.2:ℝ) :=
    by exact_mod_cast hu
  convert (hn.natMul (legScale b*legLength b r.2)).sub (hn'.natMul (legScale b*hypLength r.2)) using 1
  · push_cast; rw [hq',hu']; ring
  · push_cast; rw [←hq',←hu']; ring

/-- Native-parameter corollary with no preselected time sign and no assumed
polarization identity. `false` selects the difference leg, `true` the product
leg. No parity or coprimality restriction is needed for this implication. -/
theorem native_records_to_polar {M N T K : ℕ} (productLeg : Bool) (hN : 0<N) (hK : 2≤K)
    (hfit : T*M^2 ≤ K*N) {R : Finset SignedRecord} (hbox : ∀ r ∈ R, SignedInBox M T r)
    (hdens : T*M^2 ≤ K*R.card) {X Y : Finset Point} (hx : GraphOK X N K) (hy : GraphOK Y N K)
    (hmark : ∀ r ∈ R, NativeMarked productLeg X Y ((K:ℝ)/N) r) :
    ∃ b : Bool, PolarFamily (orientGraph b X) (orientGraph b Y) (2*M) N T K 1584 := by
  let A := R.image (legChart productLeg)
  have hKK : K ≤ K^3 := by simpa using Nat.pow_le_pow_right (by omega : 0<K) (by decide : 1≤3)
  have h4 : 4*K ≤ K^3 := Nat.mul_le_mul_right K ((by decide : 4≤2^2).trans (Nat.pow_le_pow_left hK 2))
  have hsize (B : ℕ) (h : T*M^2 ≤ K*B) : T*(2*M)^2 ≤ K^3*B := calc
    _ = 4*(T*M^2) := by ring
    _ ≤ 4*(K*B) := Nat.mul_le_mul_left _ h
    _ ≤ _ := by rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h4
  have hbox' (r : SignedRecord) (hr : r ∈ A) : SignedInBox (2*M) T r := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hr; exact legChart_box _ (hbox u hu)
  have mark (r : SignedRecord) (hr : r ∈ A) : SignedMarked (legScale productLeg) X Y
      (((K^3:ℕ):ℝ)*((2*M:ℕ):ℝ)^2/N) r := by
    have hbound := (hbox' r hr).2.2.2.2
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hr
    obtain ⟨p,hp,q,hq,he,he',hn⟩ := (hmark u hu).toSigned (hbox u hu).2.2.2.1.le
    refine ⟨p,hp,q,hq,he,he',hn.mono ?_⟩
    calc 2*((legChart productLeg u).2.1:ℝ)^2*((K:ℝ)/N) = (2*K)*((legChart productLeg u).2.1:ℝ)^2/N := by ring
         _ ≤ _ := by
           apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
           exact_mod_cast Nat.mul_le_mul ((show 2*K ≤ 4*K by omega).trans h4) (Nat.pow_le_pow_left hbound 2)
  have hl : legScale productLeg=1 ∨ legScale productLeg=2 := by cases productLeg <;> decide
  have hd : T*(2*M)^2 ≤ K^3*A.card := by rw [show A.card=R.card from legChart_card productLeg hbox]; exact hsize _ hdens
  obtain ⟨b,h⟩ := signed_records_to_polar_528 hl hN (hK.trans hKK) (hsize _ hfit) hbox' hd
    (hx.mono hKK) (hy.mono hKK) mark
  exact ⟨b,by simpa only [PolarFamily,Nat.cast_pow,←pow_mul,Nat.reduceMul] using h⟩

#print axioms native_records_to_polar

end
end P773Records
