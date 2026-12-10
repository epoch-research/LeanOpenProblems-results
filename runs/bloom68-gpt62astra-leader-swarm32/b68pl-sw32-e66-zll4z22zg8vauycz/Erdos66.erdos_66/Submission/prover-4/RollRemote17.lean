import Submission.RollCore
import Submission.OccKey17
import Submission.RollKeys13

/-! Deterministic local mass bounds used to estimate all candidate Bernoulli neighbors in
mixed-level sums. These estimates intentionally forget hue tests and allow every slope in
the tested layer, so they hold without slope-compatibility or entropy hypotheses. -/

namespace Erdos66.Roll.Remote17
open Finset Erdos66.Occ17

variable (M : Model)

/-- A possible abscissa for a fixed high row and slope, without inverting the slope. -/
def xs (c i y : ℕ) : Finset ℕ := (range (M.p c)).filter fun x =>
  x^2 % M.p c = (y * M.slope c i) % M.p c

private theorem xs_le_two (c i y : ℕ) : (xs M c i y).card ≤ 2 := by
  classical
  let p := M.p c
  let : Fact p.Prime := ⟨M.prime_p c⟩
  let R := xs M c i y
  rcases R.eq_empty_or_nonempty with he|⟨z,hz⟩
  · change R.card ≤ 2; simp [he]
  have h_mem (u : ℕ) (hu : u ∈ R) : u<p ∧ (u:ZMod p)^2=((y*M.slope c i:ℕ):ZMod p) := by
    rcases mem_filter.1 hu with ⟨h₁,h₂⟩
    refine ⟨mem_range.1 h₁,?_⟩
    have : ((u^2:ℕ):ZMod p) = ((y*M.slope c i:ℕ):ZMod p) := (ZMod.natCast_eq_natCast_iff _ _ p).2 h₂
    simpa using this
  have hs : R ⊆ {z,(-(z:ZMod p)).val} := by
    intro u hu
    rcases h_mem _ hu with ⟨hup,hu'⟩
    rcases h_mem _ hz with ⟨hzp,hz'⟩
    simp only [mem_insert, mem_singleton]
    rcases eq_or_eq_neg_of_sq_eq_sq (u:ZMod p) z (hu'.trans hz'.symm) with h|h
    · left; simpa [ZMod.val_natCast,Nat.mod_eq_of_lt hup,Nat.mod_eq_of_lt hzp] using congrArg ZMod.val h
    · right; simpa [ZMod.val_natCast,Nat.mod_eq_of_lt hup] using congrArg ZMod.val h
  exact (card_le_card hs).trans (by simpa using card_insert_le z ({(-(z:ZMod p)).val}:Finset ℕ))

/-- The lower part of the physical radix `[b,p,b,p]`, using given abscissa `x`
and the two buffer words. -/
def lower (c x w₀ w₁ : ℕ) : ℕ := M.b c * M.p c*w₁ + (M.b c*x+w₀)
def width (c : ℕ) : ℕ := M.b c*M.p c*M.b c

private theorem lower_lt (c : ℕ) {x v w : ℕ} (hx : x<M.p c) (hv : v<M.b c) (hw : w<M.b c) :
    lower M c x v w < width M c := by
  let b := M.b c; let p := M.p c
  have lo : b*x+v < b*p := calc
    _ < b*x+b := Nat.add_lt_add_left hv _
    _ = b*(x+1) := (Nat.mul_succ _ _).symm
    _ ≤ b*p := Nat.mul_le_mul_left _ hx
  exact calc
    b*p*w+(b*x+v) < b*p*w+(b*p) := Nat.add_lt_add_left lo _
    _ = b*p*(w+1) := (Nat.mul_succ _ _).symm
    _ ≤ b*p*b := Nat.mul_le_mul_left _ hw

noncomputable def loRow (c k y : ℕ) : Finset ℕ := (range k).biUnion fun i =>
  (((xs M c i y) ×ˢ ((range (M.b c)) ×ˢ (range (M.b c))))).image fun z => lower M c z.1 z.2.1 z.2.2

private theorem loRow_lt (c k y : ℕ) {r : ℕ} (hr : r ∈ loRow M c k y) : r < width M c := by
  rcases mem_biUnion.1 hr with ⟨i,_,hi⟩
  rcases mem_image.1 hi with ⟨⟨x,v,w⟩,hx,rfl⟩
  rcases mem_product.1 hx with ⟨hx,hvw⟩
  rcases mem_product.1 hvw with ⟨hv,hw⟩
  exact lower_lt M c (mem_range.1 (mem_filter.1 hx).1) (mem_range.1 hv) (mem_range.1 hw)

private theorem loRow_card (c k y : ℕ) : (loRow M c k y).card ≤ k*(2*(M.b c)^2) := by
  unfold loRow
  calc
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ _ ∈ range k, 2 * (M.b c)^2 := sum_le_sum fun i _ =>
      card_image_le.trans (by simp [card_product, sq]; exact Nat.mul_le_mul_right _ (xs_le_two M c i y))
    _ = _ := by simp

/-- The unrestricted union of raw digits in a field; buffers and hues are ignored. -/
noncomputable def rawDigit (c k : ℕ) : Finset ℕ := (range (M.p c)).biUnion fun y =>
  (loRow M c k y).image ((width M c*y)+·)

private theorem width_pos (c : ℕ) : 0<width M c :=
  Nat.mul_pos (Nat.mul_pos (M.b_pos c) (M.prime_p c).pos) (M.b_pos c)

private theorem digit_split (c k z : ℕ) (hz : z ∈ rawDigit M c k) :
    z/width M c < M.p c ∧ z%width M c ∈ loRow M c k (z/width M c) := by
  rcases mem_biUnion.1 hz with ⟨y,hy,hr⟩
  rcases mem_image.1 hr with ⟨r,hrw,rfl⟩
  have h := loRow_lt M c k y hrw
  simpa [Nat.mul_add_div (width_pos M c),Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h] using And.intro (mem_range.1 hy) hrw

private theorem rad_width (c : ℕ) : M.rad c=M.p c * width M c := by
  simp [Model.rad,width]; ring

private theorem rawDigit_lt {c k z : ℕ} (hz : z ∈ rawDigit M c k) : z<M.rad c := by
  rw [rad_width]; exact (Nat.div_lt_iff_lt_mul (width_pos M c)).1 (digit_split M c k z hz).1

private theorem rawDigit_local (c k : ℕ) : LocalBound (rawDigit M c k) (3 * (k*(2*(M.b c)^2):ℕ)) := by
  apply localBound_of_rows (rawDigit M c k) (width M c) (M.p c) (k*(2*(M.b c)^2)) (width_pos M c)
  · unfold width
    exact (Nat.le_mul_of_pos_left _ (M.b_pos c)).trans (Nat.le_mul_of_pos_right _ (M.b_pos c))
  · intro z hz; exact (digit_split M c k z hz).1
  · intro q
    have hsub : (rawDigit M c k).filter (· / width M c = q) ⊆
        (loRow M c k q).image ((width M c*q)+·) := by
      intro z hz
      rcases mem_filter.1 hz with ⟨hz, hq⟩
      refine mem_image.2 ⟨z%width M c, hq ▸ (digit_split M c k z hz).2, ?_⟩
      rw [←hq]; exact Nat.div_add_mod ..
    exact ((card_le_card hsub).trans card_image_le).trans (loRow_card M c k q)

noncomputable def wallChart (t c : ℕ) : DigitChart where
  radix := M.rad c
  fit := fun _ => rawDigit_lt M
  pos := by unfold Model.rad; positivity [M.b_pos c,(M.prime_p c).pos]
  elems := rawDigit M c (M.k t)
  C := 3 * (M.k t*(2*(M.b c)^2):ℕ)
  one_le := by
    have h : 0 < M.k t*(2*(M.b c)^2) := by positivity [M.k_pos t,M.b_pos c]
    have h' : (1:ℝ) ≤ ((M.k t*(2*(M.b c)^2):ℕ):ℝ) := by exact_mod_cast h
    linarith
  bound := rawDigit_local M c (M.k t)

private theorem peel (q B p : ℕ) :
    q % (B*p)^2 = B*p*B*(q/(B*p*B)%p) +
      (B*p*(q/(B*p)%B) + (B*(q/B%p) + q%B)) := by
  by_cases hp : p=0
  · subst p; simp [Nat.div_add_mod]
  by_cases hB : B=0
  · subst B; simp
  have hqp : (q/(B*p*B)%p) < p := Nat.mod_lt _ (Nat.pos_of_ne_zero hp)
  have hqB : q/(B*p)%B < B := Nat.mod_lt _ (Nat.pos_of_ne_zero hB)
  have hqp' : q/B%p < p := Nat.mod_lt _ (Nat.pos_of_ne_zero hp)
  have hx : B*(q/B%p) + q%B < B*p := by
    calc _ < B*(q/B%p)+B := Nat.add_lt_add_left (Nat.mod_lt _ (Nat.pos_of_ne_zero hB)) _
         _ = _ := (Nat.mul_succ _ _).symm
         _ ≤ _ := Nat.mul_le_mul_left _ hqp'
  have hw : B*p*(q/(B*p)%B) + (B*(q/B%p) + q%B) < B*p*B := by
    calc _ < B*p*(q/(B*p)%B)+B*p := Nat.add_lt_add_left hx _
         _ = _ := (Nat.mul_succ _ _).symm
         _ ≤ _ := Nat.mul_le_mul_left _ hqB
  let l := B*p*B*(q/(B*p*B)%p)+(B*p*(q/(B*p)%B)+(B*(q/B%p)+q%B))
  have hl : l < (B*p)^2 := by
    calc _ < B*p*B*(q/(B*p*B)%p)+B*p*B := Nat.add_lt_add_left hw _
         _ = B*p*B*(q/(B*p*B)%p+1) := (Nat.mul_succ _ _).symm
         _ ≤ B*p*B*p := Nat.mul_le_mul_left _ hqp
         _ = _ := by ring
  have H₀ := Nat.div_add_mod q B
  have H₁ := Nat.div_add_mod (q/B) p
  have H₂ := Nat.div_add_mod (q/(B*p)) B
  have H₃ := Nat.div_add_mod (q/(B*p*B)) p
  rw [Nat.div_div_eq_div_mul] at H₁ H₂ H₃
  have he : q=(B*p)^2*(q/(B*p*B*p))+l := by
    dsimp [l]
    linear_combination -H₀-B*H₁-B*p*H₂-B*p*B*H₃
  change q % (B*p)^2=l
  conv_lhs => rw [he]
  simp [Nat.mod_eq_of_lt hl]

theorem digit_mem {a c t : ℕ} (ha : M.raw t a) (hc : c ∈ M.wall t) :
    ((M.block c a)%(M.rad c)) ∈ (wallChart M t c).elems := by
  apply mem_biUnion.2
  refine ⟨M.y c a, mem_range.2 (Nat.mod_lt _ (M.prime_p c).pos), mem_image.2 ?_⟩
  refine ⟨lower M c (M.x c a) (M.buf₀ c a) (M.buf₁ c a), ?_, ?_⟩
  · exact mem_biUnion.2 ⟨M.label t a,mem_range.2 (Nat.mod_lt _ (M.k_pos t)), mem_image.2
      ⟨(M.x c a,M.buf₀ c a,M.buf₁ c a),mem_product.2 ⟨mem_filter.2 ⟨mem_range.2 (Nat.mod_lt _ (M.prime_p c).pos),(ha c hc).symm⟩,
        mem_product.2 ⟨mem_range.2 (Nat.mod_lt _ (M.b_pos c)), mem_range.2 (Nat.mod_lt _ (M.b_pos c))⟩⟩,rfl⟩⟩
  · exact (peel _ _ _).symm

/-- Chart list for a contiguous active subwindow `[first,first+num)` of epoch `t`. -/
noncomputable def charts (t first num : ℕ) : List DigitChart :=
  (List.range' first num).map (wallChart M t)

private theorem charts_zero (t c : ℕ) : charts M t c 0 = [] := rfl
private theorem charts_succ (t c d : ℕ) : charts M t c (d+1) = wallChart M t c :: charts M t (c+1) d := by
  simp [charts, List.range'_succ]

private theorem charts_U (t c d : ℕ) : M.U c * span (charts M t c d) = M.U (c+d) := by
  induction d generalizing c with
  | zero => simp [charts_zero]
  | succ d ih =>
    rw [charts_succ, span_cons, ←Nat.mul_assoc]
    change M.U (c+1)*span (charts M t (c+1) d)=_
    rw [ih]; congr 1; omega

/-- Base register in a word decomposition at two physical `Model.U` boundaries. -/
def gap (c e : ℕ) : ℕ := M.U e / M.U c
private theorem Ugap {c e : ℕ} (h : c≤e) : M.U c * gap M c e = M.U e := Nat.mul_div_cancel_left' (M.U_dvd_U h)
private theorem gap_pos {c e : ℕ} (h:c≤e) : 0 < gap M c e := by
  have hp := M.U_pos e; rw [←Ugap M h] at hp; exact Nat.pos_of_mul_pos_left hp
private theorem charts_span (t c e : ℕ) (h:c≤e) : span (charts M t c (e-c)) = gap M c e := by
  apply Nat.eq_of_mul_eq_mul_left (M.U_pos c)
  rw [charts_U, Ugap M h]; congr 1; omega

private theorem cut_mod {c e : ℕ} (h:c≤e) (a : ℕ) :
    (a%M.U e)/M.U c = M.block c a % gap M c e := by
  change a%M.U e/M.U c=a/M.U c % gap M c e
  nth_rw 1 [←Ugap M h]; exact Nat.mod_mul_right_div_self ..
private theorem cut_qr {c e : ℕ} (h:c≤e) (a : ℕ) :
    M.block c a = gap M c e*M.block e a + (a%M.U e)/M.U c := by
  have hh : M.block c a / gap M c e = M.block e a := by
    simp only [Model.block,Nat.div_div_eq_div_mul,Ugap M h]
  rw [cut_mod M h, ←hh]; exact (Nat.div_add_mod _ _).symm

/-- Every raw endpoint, ignoring tags, projects into the digit-product union. -/
theorem block_bundle {a c t d : ℕ} (ha : M.raw t a)
    (hc : M.left t≤c) (hd : c+d≤t) :
    ∃ r ∈ bundle (charts M t c d),
      M.block c a = span (charts M t c d)*M.block (c+d) a + r := by
  induction d generalizing c with
  | zero => exact ⟨0,by simp [charts_zero,bundle],by simp [charts_zero]⟩
  | succ d ih =>
    obtain ⟨r,hr,hreq⟩ := ih (c:=c+1) (by omega) (by omega)
    have hdigit := digit_mem M ha (show c∈M.wall t by exact mem_Ico.2 ⟨hc,by omega⟩)
    let val := M.block c a % M.rad c
    rw [charts_succ,span_cons]
    refine ⟨M.rad c*r+val, mem_pack.2 ⟨r,hr,val,hdigit,rfl⟩, ?_⟩
    have hdec : M.block c a = M.rad c * M.block (c+1) a + val := by
      have he : M.block (c+1) a = M.block c a / M.rad c := by simp [Model.block,M.U_succ,Nat.div_div_eq_div_mul]
      rw [he]; exact (Nat.div_add_mod _ _).symm
    change M.block c a=M.rad c * span (charts M t (c+1) d)*M.block (c+(d+1)) a+(M.rad c*r+val)
    rw [hdec,hreq,show c+1+d=c+(d+1) by omega]; ring

private theorem trunc_mem {a c e t : ℕ} (ha:M.raw t a) (hc:M.left t≤c) (hce:c≤e) (he:e≤t) :
    (a%M.U e)/M.U c ∈ bundle (charts M t c (e-c)) := by
  have hidx : c+(e-c)=e := by omega
  obtain ⟨r,hr,hrq⟩ := block_bundle M ha hc (c:=c) (d:=e-c) (by omega)
  rw [cut_mod M hce,hrq,←charts_span M t c e hce]
  simpa [Nat.mod_eq_of_lt (bundle_lt hr)] using hr

private theorem one_local (r : ℕ) : LocalBound {r} 1 := by
  intro s t
  cases t with
  | zero => simp
  | succ t =>
    have hs : (({r}:Finset ℕ) ∩ Ico s (s+(t+1))).card ≤ 1 := card_le_one.mpr fun x hx y hy =>
      (mem_singleton.1 (mem_inter.1 hx).1).trans (mem_singleton.1 (mem_inter.1 hy).1).symm
    have hr : ((({r}:Finset ℕ) ∩ Ico s (s+(t+1))).card:ℝ) ≤ 1 := by exact_mod_cast hs
    simpa using hr.trans (Real.one_le_sqrt.2 (by exact_mod_cast Nat.succ_pos t) : 1≤Real.sqrt (t.succ:ℝ))

private theorem bundle_card_le (cs : List DigitChart) : ((bundle cs).card:ℝ) ≤ loss cs * Real.sqrt (span cs) := by
  have hsub : bundle cs ⊆ Ico 0 (0+span cs) := fun _ h => mem_Ico.2 (by have := bundle_lt h; omega)
  simpa only [inter_eq_left.2 hsub] using localBound_bundle cs 0 (span cs)

/-- Explicit local-geometry loss for projecting new-only raw fields. -/
noncomputable def highLoss (r s : ℕ) : ℝ :=
  ∏ c ∈ Ico (max r (M.left s)) s, (12 * (M.k s : ℝ) * (M.b c : ℝ)^2)

private theorem loss_eq (t c d : ℕ) : loss (charts M t c d) =
    ∏ i ∈ Ico c (c+d), (12*(M.k t:ℝ)*(M.b i:ℝ)^2) := by
  induction d generalizing c with
  | zero => simp [charts_zero,loss]
  | succ d ih =>
    rw [charts_succ,loss,ih,prod_eq_prod_Ico_succ_bot (by omega : c < c+(d+1)),show c+1+d=c+(d+1) by omega]
    congr 1
    simp [wallChart]; ring

/-- For a fixed new key `j`, the complement `n-x` has square-root bounded upper
projection even when old & new windows are disjoint. The digits in the gap then
are fixed by `j.lo`; the digits above the window are fixed by `j.hi`. -/
private theorem exists_projection (t s : ℕ) (ht : t≤ s) (j : Key) :
    ∃ D : Finset ℕ, LocalBound D (2*highLoss M t s) ∧ ∀ y : ℕ,
      M.raw s y → M.key s y = j → M.block t y ∈ D := by
  classical
  let g := max t (M.left s)
  have htg : t≤g := le_max_left ..
  have hgs : g≤ s := max_le ht (M.left_le s)
  have hlg : M.left s≤g := le_max_right ..
  let cs := charts M s g (s-g)
  let m := gap M t g
  let v := gap M g s
  let z := if t≤M.left s then j.lo / M.U t else 0
  let off := m*(v*j.hi)+z
  let D := (pack m {0} (bundle cs)).image (off+·)
  refine ⟨D,?_,?_⟩
  · have hLoss : loss cs = highLoss M t s := by
      simp only [cs,loss_eq,show g+(s-g)=s by omega,highLoss,g]
    have hp := localBound_pack (gap_pos M htg)
      (show ∀ a ∈ ({0}:Finset ℕ), a < m by simpa [m] using gap_pos M htg)
      (C:=1) (D:=loss cs) le_rfl (loss_one_le cs) (one_local 0) (localBound_bundle cs)
    simpa only [mul_one,hLoss] using localBound_shift hp off
  · intro y hy hj
    obtain ⟨hlo,hhi⟩ : y%M.L s=j.lo ∧ M.block s y=j.hi := ⟨congrArg Key.lo hj,congrArg Key.hi hj⟩
    have hz : (y%M.U g)/M.U t=z := by
      dsimp [z,g]
      split_ifs with h
      · rw [max_eq_right h]; rw [←hlo]; rfl
      · rw [max_eq_left (by omega),Nat.div_eq_of_lt (Nat.mod_lt _ (M.U_pos t))]
    let q := (y % M.U s)/M.U g
    have hq : q ∈ bundle cs := trunc_mem M hy hlg hgs (by rfl)
    refine mem_image.2 ⟨m*q+0,mem_pack.2 ⟨q,hq,0,mem_singleton_self _,rfl⟩,?_⟩
    dsimp only [off,m,v,q]
    rw [cut_qr M htg,cut_qr M hgs,hhi,hz]; ring

/-- Hard direction of the mid-remote degree bound: fixing the larger key `j`,
count distinct *old addresses* inside `[lo,lo+len)`. The denominator under the
square root is the old top `U t`, not the new chart size. -/
theorem old_address_card (hl : Monotone M.left) {n t s lo len : ℕ} (ht : t≤ s)
    (S : Finset ℕ) (j : Key) (hcon : ∀ x ∈ S, x≤ n)
    (hwin : ∀ x ∈ S, x ∈ Ico lo (lo+len)) (hraw : ∀ x ∈ S, M.raw s (n-x))
    (hkey : ∀ x ∈ S, M.key s (n-x)=j) :
    ((S.image (key (M.L t) (M.U t))).card:ℝ) ≤ 4*highLoss M t s*Real.sqrt (len/M.U t+2 : ℕ) := by
  obtain ⟨D,hD,hs⟩ := exists_projection M t s ht j
  have hlw : ∀ x ∈ S, x % M.L t = (n-j.lo)%M.L t := fun x hx =>
    mirror_mod_eq_of_lower (hcon x hx) (congrArg Key.lo (hkey x hx)) (M.L_dvd_L hl ht)
  have h := key_card_loc S D n (M.L t) (M.U t) ((n-j.lo)%M.L t) lo len hcon hwin hlw (fun x hx => hs _ (hraw _ hx) (hkey _ hx)) hD
  linarith

/-- The complete bound for the mid-remote old degree at a fixed new key, including tag entropy. -/
noncomputable def oldDegree (t s len : ℕ) : ℝ :=
  4 * highLoss M t s * Real.sqrt (len / M.U t + 2 : ℕ) * M.tagCap t

/-- Candidate left vertices for the actual edge multiplicity. Monotonicity is only
used for divisibility of the lower registers. There is no need for intersecting
windows, tag stability, slope inversion, or any regularity of the filter. -/
theorem old_edge_card (hl : Monotone M.left) {n t s lo len : ℕ} (ht : t≤ s)
    (K : Finset Key) (E : Finset (ℕ × ℕ)) (keep : ℕ → ℕ → Prop)
    (hE : E ⊆ M.pairs n t s keep) (hwin : ∀ e ∈ E, e.1 ∈ Ico lo (lo+len)) (j : Key) :
    ((K.filter fun i => M.edges t s E i j ≠ 0).card:ℝ) ≤ oldDegree M t s len := by
  classical
  let T := M.tagMenu t
  have hT := M.card_tagMenu t
  have hmem := M.keyTag_mem t
  let S := (Ico lo (lo+len)).filter fun x => x≤ n ∧ M.raw s (n-x) ∧ M.key s (n-x) = j
  let B := S.image (key (M.L t) (M.U t))
  let A := K.filter fun i => M.edges t s E i j ≠ 0
  have hs x (hx : x ∈ S) := mem_filter.mp hx
  have hBcard : (B.card : ℝ) ≤ 4 * highLoss M t s * Real.sqrt (len / M.U t + 2 : ℕ) :=
    old_address_card M hl ht S j (fun x hx => (hs x hx).2.1) (fun x hx => (hs x hx).1)
      (fun x hx => (hs x hx).2.2.1) (fun x hx => (hs x hx).2.2.2)
  have hsub : A ⊆ (B ×ˢ T).image (fun u => Key.mk t u.1.1 u.1.2 u.2) := by
    intro i hi
    obtain ⟨⟨x,y⟩,he⟩ := card_ne_zero.mp (mem_filter.mp hi).2
    obtain ⟨he,hi,hj⟩ := mem_filter.mp he
    have hw := hwin _ he
    obtain ⟨had,_,_,_,_,_,hy,_⟩ := mem_filter.mp (hE he)
    have hn : x+y = n := HasAntidiagonal.mem_antidiagonal.mp had
    have hxS : x ∈ S := mem_filter.mpr ⟨hw,by omega,by simpa [←hn] using hy,by simpa [←hn] using hj⟩
    exact mem_image.mpr ⟨(key (M.L t) (M.U t) x,(M.key t x).tags),
      mem_product.mpr ⟨mem_image.mpr ⟨x,hxS,rfl⟩,hmem x⟩,hi⟩
  have hcard : A.card ≤ B.card * T.card := ((card_le_card hsub).trans card_image_le).trans_eq (card_product ..)
  calc (A.card:ℝ) ≤ B.card*T.card := by exact_mod_cast hcard
       _ ≤ _ := mul_le_mul_of_nonneg_right hBcard (by positivity)
       _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hT) (le_trans (Nat.cast_nonneg _) hBcard)

/-- An actual weighted-star sum over *any* finite pool of keys. Both upper bounds
need only hold on neighbors. The total support need not be explicitly enumerated. -/
theorem old_edge_sum (hl : Monotone M.left) {n t s lo len : ℕ} (ht : t≤ s)
    (K : Finset Key) (E : Finset (ℕ × ℕ)) (keep : ℕ → ℕ → Prop)
    (hE : E ⊆ M.pairs n t s keep) (hwin : ∀ e ∈ E, e.1 ∈ Ico lo (lo+len)) (j : Key)
    (rate : Key → ℝ) {p W : ℝ} (hp : 0≤p) (hW : 0≤W)
    (hw : ∀ i ∈ K, M.edges t s E i j ≠ 0 → (M.edges t s E i j:ℝ) ≤ W)
    (hr : ∀ i ∈ K, M.edges t s E i j ≠ 0 → rate i ≤ p) :
    ∑ i ∈ K, rate i * M.edges t s E i j ≤ oldDegree M t s len * (p*W) := by
  classical
  let A := K.filter fun i => M.edges t s E i j ≠ 0
  calc ∑ i ∈ K, rate i * M.edges t s E i j = ∑ i ∈ A, rate i * M.edges t s E i j := by
         apply (sum_filter_of_ne _).symm
         intro i _ hi hz; simp [hz] at hi
       _ ≤ ∑ _ ∈ A, p * W := by
         apply sum_le_sum
         intro i hi
         obtain ⟨hi,hz⟩ := mem_filter.mp hi
         exact mul_le_mul (hr _ hi hz) (hw _ hi hz) (Nat.cast_nonneg _) hp
       _ = (A.card:ℝ)*(p*W) := by simp
       _ ≤ _ := mul_le_mul_of_nonneg_right (old_edge_card M hl ht K E keep hE hwin j) (mul_nonneg hp hW)

/-- Use an old epoch as its own bin, without a separate sub-bin argument. -/
theorem old_edge_sum_epoch (hl : Monotone M.left) {n t s : ℕ} (ht : t≤ s)
    (K : Finset Key) (E : Finset (ℕ × ℕ)) (keep : ℕ → ℕ → Prop)
    (hE : E ⊆ M.pairs n t s keep) (j : Key) (rate : Key → ℝ) {p W : ℝ}
    (hp : 0≤p) (hW : 0≤W) (hw : ∀ i ∈ K, M.edges t s E i j ≠ 0 → (M.edges t s E i j:ℝ) ≤ W)
    (hr : ∀ i ∈ K, M.edges t s E i j ≠ 0 → rate i ≤ p) :
    ∑ i ∈ K, rate i * M.edges t s E i j ≤ oldDegree M t s (M.N (t+1)) * (p*W) :=
  by
    classical
    exact old_edge_sum M hl ht K E keep hE (lo:=0) (fun e he => mem_Ico.mpr
      ⟨Nat.zero_le _,by simpa using (mem_filter.mp (hE he)).2.2.1⟩) j rate hp hW hw hr

/-- Crude stage-wise envelope often used by the asymptotic budgeter: growth in the size of
the field has been completely eliminated. -/
theorem highLoss_le (t s B : ℕ) (hB : ∀ c ∈ M.wall s, M.b c ≤ B) :
    highLoss M t s ≤ (12*(M.k s:ℝ)*(B:ℝ)^2)^(s-M.left s) := by
  let V := Ico (max t (M.left s)) s
  have hsub : V ⊆ M.wall s := fun c hc => mem_Ico.mpr ⟨(le_max_right ..).trans (mem_Ico.mp hc).1,(mem_Ico.mp hc).2⟩
  calc highLoss M t s ≤ ∏ c ∈ M.wall s, (12*(M.k s:ℝ)*(M.b c:ℝ)^2) := by
         apply prod_le_prod_of_subset_of_one_le hsub (by intros; positivity)
         intro c _ _
         have hb : (1 : ℝ) ≤ M.b c := by exact_mod_cast M.b_pos c
         have hk : (1 : ℝ) ≤ M.k s := by exact_mod_cast M.k_pos s
         nlinarith [mul_le_mul hb hb zero_le_one (by linarith : (0:ℝ) ≤ M.b c), mul_le_mul_of_nonneg_right hk (sq_nonneg (M.b c:ℝ))]
       _ ≤ ∏ _ ∈ M.wall s, (12*(M.k s:ℝ)*(B:ℝ)^2) := by
         apply prod_le_prod (by intros; positivity)
         intro c hc; gcongr; exact_mod_cast hB c hc
       _ = _ := by simp [Model.wall]

end Erdos66.Roll.Remote17
