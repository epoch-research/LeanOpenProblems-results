import Submission.Local

/-! # Upper bound for the raw mass of a truncated, midremote mixed-radix slice -/

namespace Erdos66.Roll.RemoteMass
open Finset
variable (M : Model)

private lemma Rpos (c : ℕ) : 0 < M.rad c := by
  have := M.b_pos c; have := (M.prime_p c).pos
  unfold Model.rad; positivity
private lemma Upos (c : ℕ) : 0 < M.U c := by
  induction c with
  | zero => exact M.seed_pos
  | succ c h => exact Nat.mul_pos h (Rpos M c)

def digit (c a : ℕ) := M.block c a % M.rad c

lemma digit_lt (c a : ℕ) : digit M c a < M.rad c := Nat.mod_lt _ (Rpos M c)

lemma digit_eq (c a : ℕ) :
    digit M c a = M.buf₀ c a + M.b c * (M.x c a + M.p c * (M.buf₁ c a + M.b c * M.y c a)) := by
  have hb := M.b_pos c; have hp := (M.prime_p c).pos
  set B := M.block c a
  have h0 := Nat.mod_add_div B (M.b c)
  have h1 := Nat.mod_add_div (B / M.b c) (M.p c)
  have h2 := Nat.mod_add_div (B/(M.b c*M.p c)) (M.b c)
  have h3 := Nat.mod_add_div (B/(M.b c*M.p c*M.b c)) (M.p c)
  rw [Nat.div_div_eq_div_mul] at h1 h2 h3
  change B % M.rad c = B % M.b c + M.b c * (_ + M.p c * (_ + M.b c * _))
  dsimp only [Model.buf₁, Model.y, Model.x]
  have hz : B = B % M.b c + M.b c * (B/M.b c%M.p c + M.p c * (B/(M.b c*M.p c)%M.b c + M.b c * (B/(M.b c*M.p c*M.b c)%M.p c)))
      + M.rad c * (B/(M.b c*M.p c*M.b c*M.p c)) := by
    unfold Model.rad
    linear_combination -h0 - M.b c*h1 - (M.b c*M.p c)*h2 - (M.b c*M.p c*M.b c)*h3
  have hrad : M.b c*M.p c*M.b c*M.p c = M.rad c := by unfold Model.rad; ring
  rw [hrad] at hz
  have hm := Nat.mod_add_div B (M.rad c)
  change _ = B%M.b c + M.b c * (B/M.b c%M.p c + M.p c * (B/(M.b c*M.p c)%M.b c + M.b c * (B/(M.b c*M.p c*M.b c)%M.p c)))
  omega

lemma prefix_succ (c a : ℕ) : a % M.U (c+1) = a%M.U c + M.U c*digit M c a := by
  exact Nat.mod_mul

lemma comp_of_sum {p x y z : ℕ} (hx : x < p) (hy : y < p) (hz : (x+y)%p=z) :
    complement p z x = y := by
  dsimp [complement]
  subst z
  rcases le_or_gt p (x+y) with h|h
  · have h' : (x+y)%p=x+y-p := by apply Nat.mod_eq_sub_mod h |>.trans; exact Nat.mod_eq_of_lt (by omega)
    rw [h']; have he : x+y-p+p-x = y := by omega
    simp [he, Nat.mod_eq_of_lt hy]
  · rw [Nat.mod_eq_of_lt h]; have he : x+y+p-x=y+p := by omega
    simp [he,Nat.mod_eq_of_lt hy]

lemma carry_exists {p q a b n : ℕ} (hp : 0<p) (hn : a+b=n) :
    ∃ e : Fin 2, ((a/q%p)+(b/q%p))%p = complement p (n/q%p) e := by
  subst n
  have lo : a/q+b/q≤(a+b)/q := Nat.div_add_div_le_add_div .. 
  have hi := Nat.add_div_le_div_add_div_add_one (a:=a) (b:=b) (c:=q)
  let e := (a+b)/q - (a/q + b/q)
  have he : e<2 := by dsimp [e]; omega
  refine ⟨⟨e,he⟩, ?_⟩
  rw [←Nat.add_mod]
  have H : a/q+b/q+e=(a+b)/q := by dsimp [e]; omega
  by_cases hp1 : p=1
  · simp [hp1,complement,Nat.mod_one]
  · symm; apply comp_of_sum (x:=e) (y:=(a/q+b/q)%p) (by omega) (Nat.mod_lt _ hp)
    rw [Nat.add_mod_mod, Nat.add_comm, H]

lemma plane_pair {c i j n a b : ℕ} (hn : a+b=n)
    (ha : M.y c a = M.decCoord c i (M.x c a))
    (hb : M.y c b = M.decCoord c j (M.x c b)) :
    ∃ d e : Fin 2, M.root c i j (complement (M.p c) (M.x c n) d)
      (complement (M.p c) (M.y c n) e) (M.x c a) := by
  have hp := (M.prime_p c).pos
  have hX (a) : M.x c a = a/(M.U c*M.b c)%M.p c := by
    simp only [Model.x,Model.block,Nat.div_div_eq_div_mul]
  have hY (a) : M.y c a = a/(M.U c*(M.b c*M.p c*M.b c))%M.p c := by
    simp only [Model.y,Model.block,Nat.div_div_eq_div_mul]
  obtain ⟨d,hd⟩ := carry_exists (q:=M.U c*M.b c) hp hn
  obtain ⟨e,he⟩ := carry_exists (q:=M.U c*(M.b c*M.p c*M.b c)) hp hn
  simp_rw [← hX] at hd; simp_rw [← hY] at he
  refine ⟨d,e,Nat.mod_lt _ hp, ?_⟩
  rw [comp_of_sum (x:=M.x c a) (y:=M.x c b) (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) hd, ←ha, ←hb, he]


/-- All possible left abscissae for the four possible carry variants of a shared factor. -/
noncomputable def possibleX (c i j n : ℕ) : Finset ℕ := by
  classical
  exact (univ : Finset (Fin 2 × Fin 2)).biUnion fun d => (range (M.p c)).filter fun x =>
    M.root c i j (complement (M.p c) (M.x c n) d.1) (complement (M.p c) (M.y c n) d.2) x

def RootTwo (c i j : ℕ) : Prop := by
  classical
  exact ∀ X < M.p c, ∀ Y < M.p c, ((range (M.p c)).filter (M.root c i j X Y)).card ≤ 2

lemma card_possibleX {c i j n : ℕ} (hr : RootTwo M c i j) : (possibleX M c i j n).card ≤ 8 := by
  classical
  unfold possibleX
  refine card_biUnion_le.trans ((sum_le_sum (fun d hd => hr _ (Nat.mod_lt _ (M.prime_p c).pos) _ (Nat.mod_lt _ (M.prime_p c).pos))).trans ?_)
  simp

lemma mem_possibleX {c i j n a b : ℕ} (hn : a+b=n)
    (ha : M.y c a = M.decCoord c i (M.x c a))
    (hb : M.y c b = M.decCoord c j (M.x c b)) :
    M.x c a ∈ possibleX M c i j n := by
  classical
  obtain ⟨d,e,h⟩ := plane_pair M hn ha hb
  apply mem_biUnion.mpr
  exact ⟨(d,e), mem_univ _, mem_filter.mpr ⟨mem_range.mpr h.1, h⟩⟩

/-- Packed digit domain for one point constrained to a graph, with a specified abscissa set. -/
def graphDigits (c i : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (((range (M.b c) ×ˢ range (M.b c)) ×ˢ S).image fun t =>
    t.1.1 + M.b c * (t.2 + M.p c * (t.1.2 + M.b c * M.decCoord c i t.2)))

lemma graphDigits_card (c i : ℕ) (S : Finset ℕ) : (graphDigits M c i S).card ≤ (M.b c)^2*S.card := by
  exact card_image_le.trans_eq (by simp [pow_two])

lemma graphDigits_mem {c i a : ℕ} {S : Finset ℕ}
    (ha : M.y c a=M.decCoord c i (M.x c a)) (hx : M.x c a∈S) :
    digit M c a∈graphDigits M c i S := by
  apply mem_image.mpr
  refine ⟨((M.buf₀ c a,M.buf₁ c a),M.x c a), ?_, ?_⟩
  · simp only [mem_product, mem_range]
    exact ⟨⟨Nat.mod_lt _ (M.b_pos c),Nat.mod_lt _ (M.b_pos c)⟩,hx⟩
  · rw [digit_eq M c a,ha]

/-- For an only-right active factor encode the *right* digit, otherwise the left. -/
def chosen (t s c a b : ℕ) : ℕ := if c ∈ M.wall t then digit M c a else if c ∈ M.wall s then digit M c b else digit M c a

noncomputable def domain (n t s i j c : ℕ) : Finset ℕ :=
  if c ∈ M.wall t then graphDigits M c i (if c ∈ M.wall s then possibleX M c i j n else range (M.p c))
  else if c ∈ M.wall s then graphDigits M c j (range (M.p c)) else range (M.rad c)

def dcap (t s c : ℕ) := if c ∈ M.wall t then (M.b c)^2*(if c ∈ M.wall s then 8 else M.p c)
  else if c ∈ M.wall s then (M.b c)^2*M.p c else M.rad c

lemma card_domain {n t s i j c : ℕ} (hr : c∈M.wall t → c∈M.wall s → RootTwo M c i j) :
    (domain M n t s i j c).card ≤ dcap M t s c := by
  by_cases ht : c∈M.wall t <;> by_cases hs : c∈M.wall s <;> simp only [domain,dcap,ht,hs,if_true,if_false,card_range]
  · exact (graphDigits_card ..).trans (Nat.mul_le_mul_left _ (card_possibleX M (hr ht hs)))
  · simpa using graphDigits_card M c i (range (M.p c))
  · simpa using graphDigits_card M c j (range (M.p c))
  · rfl

lemma chosen_mem {n t s i j c a b : ℕ} (hn:a+b=n)
    (ha : c∈M.wall t → M.y c a=M.decCoord c i (M.x c a))
    (hb : c∈M.wall s → M.y c b=M.decCoord c j (M.x c b)) :
    chosen M t s c a b ∈ domain M n t s i j c := by
  by_cases ht : c∈M.wall t <;> by_cases hs : c∈M.wall s <;> simp only [chosen,domain,ht,hs,if_true,if_false,mem_range]
  · exact graphDigits_mem M (ha ht) (mem_possibleX M hn (ha ht) (hb hs))
  · exact graphDigits_mem M (ha ht) (mem_range.2 (Nat.mod_lt _ (M.prime_p c).pos))
  · exact graphDigits_mem M (hb hs) (mem_range.2 (Nat.mod_lt _ (M.prime_p c).pos))
  · exact digit_lt ..


lemma chosen_inj {a a' b b' n t s z : ℕ} (hab : a+b=n) (hab' : a'+b'=n)
    (hhi : a/M.U z = a'/M.U z) (hlo : a%M.seed=a'%M.seed)
    (hsame : ∀ c<z, chosen M t s c a b = chosen M t s c a' b') :
    a=a' := by
  have hh : ∀ c, c≤z → a%M.U c=a'%M.U c := by
    intro c hc
    induction c with
    | zero => exact hlo
    | succ c IH =>
      have hc' : c<z := by omega
      have h := hsame c hc'
      have hL := IH hc'.le
      have hN {m : ℕ} : a+b ≡ a'+b' [MOD m] := by rw [hab,hab']
      by_cases ht : c∈M.wall t <;> by_cases hs : c∈M.wall s <;>
        simp only [chosen,ht,hs,if_true,if_false] at h
      · rw [prefix_succ, prefix_succ, hL, h]
      · rw [prefix_succ, prefix_succ, hL, h]
      · have hR : b%M.U c = b'%M.U c := Nat.ModEq.add_left_cancel hL hN
        have hR' : b%M.U (c+1)=b'%M.U (c+1) := by rw [prefix_succ, prefix_succ, hR, h]
        exact Nat.ModEq.add_right_cancel hR' hN
      · rw [prefix_succ, prefix_succ, hL, h]
  have e₁ := Nat.mod_add_div a (M.U z)
  rw [hh z le_rfl,hhi,Nat.mod_add_div] at e₁
  exact e₁.symm

theorem count_fixed {E : Finset (ℕ×ℕ)} {Y z n t s i j : ℕ}
    (hY : ∀ e ∈ E,e.1 <Y) (he : ∀ e ∈ E,e.1+e.2=n)
    (ha : ∀ e ∈ E,∀ c<z, c∈M.wall t → M.y c e.1=M.decCoord c i (M.x c e.1))
    (hb : ∀ e ∈ E,∀ c<z, c∈M.wall s → M.y c e.2=M.decCoord c j (M.x c e.2))
    (hr : ∀ c<z,c∈M.wall t → c∈M.wall s → RootTwo M c i j) :
    E.card ≤ (Y / M.U z + 1) * M.seed * ∏ c∈range z, dcap M t s c := by
  classical
  let dec := fun e : ℕ×ℕ => ((e.1/M.U z,e.1%M.seed), fun (c : ℕ) (_ : c ∈ range z) => chosen M t s c e.1 e.2)
  let D := (range (Y/M.U z+1) ×ˢ range M.seed) ×ˢ (range z).pi (domain M n t s i j)
  have h₁ : Set.MapsTo dec (E : Set (ℕ×ℕ)) D := by
    intro e h; refine mem_product.2 ⟨mem_product.2 ⟨mem_range.2 ?_, mem_range.2 (Nat.mod_lt _ M.seed_pos)⟩, mem_pi.2 ?_⟩
    · exact Nat.lt_succ_of_le (Nat.div_le_div_right (hY _ h).le)
    · exact fun c hc => chosen_mem M (he _ h) (ha _ h c (mem_range.1 hc)) (hb _ h c (mem_range.1 hc))
  have h₂ : Set.InjOn dec (E : Set (ℕ×ℕ)) := by
    rintro ⟨a,b⟩ h ⟨a',b'⟩ h' hd
    obtain ⟨⟨hh,hl⟩,hf⟩ := (@Prod.ext_iff _ _ _ _).1 hd |>.imp (fun v => Prod.ext_iff.mp v) id
    have hw (c:ℕ) (hc:c<z) : chosen M t s c a b = chosen M t s c a' b' := congrFun (congrFun hf c) (mem_range.mpr hc)
    have hn := he (a,b) h; have hn' := he (a',b') h'
    have hh' := chosen_inj M hn hn' hh hl hw
    exact Prod.ext hh' (by dsimp at hh' hn hn'; omega)
  refine (card_le_card_of_injOn dec h₁ h₂).trans ?_
  dsimp only [D]
  simp only [card_product,card_range,card_pi]
  exact Nat.mul_le_mul_left _ (prod_le_prod' (fun c hc => card_domain M (hr c (mem_range.mp hc))))


lemma dec_of_raw {a c t : ℕ} (hr:M.raw t a) (hc:c∈M.wall t)
    (hu : (M.slope c (M.label t a) : ZMod (M.p c)) ≠ 0) :
    M.y c a = M.decCoord c (M.label t a) (M.x c a) := by
  have : Fact (Nat.Prime (M.p c)) := ⟨M.prime_p c⟩
  have eq1 := (ZMod.natCast_eq_natCast_iff _ _ (M.p c)).mpr (hr _ hc)
  push_cast at eq1
  have eq2 : (M.y c a : ZMod (M.p c)) = (M.x c a : ZMod (M.p c))^2*(M.slope c (M.label t a) : ZMod (M.p c))⁻¹ := by
    rw [←eq1, mul_inv_cancel_right₀ hu]
  have hv : M.y c a < M.p c := Nat.mod_lt _ (M.prime_p _).pos
  unfold Model.decCoord
  rw [←ZMod.val_natCast (M.p c) (_*_ : ℕ)]
  push_cast; rw [ZMod.natCast_zmod_val, ←eq2, ZMod.val_natCast_of_lt hv]

/-- Cardinality bound for a slice, before multiplying the digit caps and cancelling densities. -/
theorem count_pairs {Y z n t s : ℕ} {keep : ℕ → ℕ → Prop}
    (hY : ∀ a b, keep a b → a<Y)
    (hA : ∀ c∈M.wall t, ∀ i < M.k t, (M.slope c i : ZMod (M.p c)) ≠ 0)
    (hB : ∀ c∈M.wall s, ∀ j < M.k s, (M.slope c j : ZMod (M.p c)) ≠ 0)
    (hr : ∀ c<z,c∈M.wall t → c∈M.wall s → ∀ i<M.k t, ∀ j<M.k s, RootTwo M c i j) :
    (M.pairs n t s keep).card ≤ (M.k t * M.k s)*((Y/M.U z+1)*M.seed*∏ c∈range z, dcap M t s c) := by
  classical
  let E := M.pairs n t s keep
  let pairLab := fun (e : ℕ×ℕ) ↦ (M.label t e.1,M.label s e.2)
  let S := range (M.k t) ×ˢ range (M.k s)
  have hv : Set.MapsTo pairLab E S := by
    intro e _; exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (M.k_pos _)),mem_range.mpr (Nat.mod_lt _ (M.k_pos _))⟩
  change E.card ≤ _
  rw [card_eq_sum_card_fiberwise hv]
  have bound (q : ℕ×ℕ) (hq : q∈S) : ((E.filter (fun e => pairLab e=q)).card) ≤
      (Y/M.U z+1)*M.seed*∏ c∈range z, dcap M t s c := by
    have hi := mem_range.mp (mem_product.mp hq).1; have hj := mem_range.mp (mem_product.mp hq).2
    apply count_fixed M (n:=n) (i:=q.1) (j:=q.2)
    · intro e h
      exact hY _ _ (mem_filter.mp (mem_filter.mp h).1).2.2.2.2.2.2.2
    · intro e h
      exact mem_antidiagonal.mp (mem_filter.mp (mem_filter.mp h).1).1
    · intro e h c _ hc; obtain ⟨he,hq'⟩ := mem_filter.mp h
      have heA := (mem_filter.mp he).2.2.2.2.2.1
      have hi' : M.label t e.1=q.1 := congrArg Prod.fst hq'
      rw [←hi']; exact dec_of_raw M heA hc (hA _ hc _ (Nat.mod_lt _ (M.k_pos _)))
    · intro e h c _ hc; obtain ⟨he,hq'⟩ := mem_filter.mp h
      have heB := (mem_filter.mp he).2.2.2.2.2.2.1
      have hj' : M.label s e.2=q.2 := congrArg Prod.snd hq'
      rw [←hj']; exact dec_of_raw M heB hc (hB _ hc _ (Nat.mod_lt _ (M.k_pos _)))
    · intro c hz ht hs; exact hr c hz ht hs _ hi _ hj
  exact (sum_le_sum bound).trans_eq (by simp [S])

def fac (t c : ℕ) := if c∈M.wall t then M.p c else 1
/-- Truncated prime-density denominator of epoch `t` on digits below `z`. -/
def truncDen (t z : ℕ) := ∏ c ∈ range z, fac M t c

lemma truncDen_all {t z : ℕ} (h:t≤z) : truncDen M t z = M.den t := by
  have hs : M.wall t ⊆ range z := by intro c hc; exact mem_range.2 ((mem_Ico.mp hc).2.trans_le h)
  simp [truncDen,fac,prod_ite_mem,inter_eq_right.mpr hs,Model.den]

lemma cap_id (t s c : ℕ) : dcap M t s c * fac M t c * fac M s c =
    M.rad c * (if c ∈ M.wall t∩M.wall s then 8 else 1) := by
  by_cases h:c∈M.wall t <;> by_cases e:c∈M.wall s <;> simp [dcap,fac,Model.rad,e,h] <;> ring

lemma U_eq_prod_rad (z : ℕ) : M.U z = M.seed * ∏ c ∈ range z, M.rad c := by
  induction z with
  | zero => simp [Model.U]
  | succ z ih => simp [Model.U,ih,prod_range_succ,mul_assoc]

theorem count_pairs_normalized {Y z n t s : ℕ} {keep : ℕ → ℕ → Prop}
    (htz : t ≤ z) (hY : ∀ a b, keep a b → a<Y)
    (hA : ∀ c∈M.wall t, ∀ i < M.k t, (M.slope c i : ZMod (M.p c)) ≠ 0)
    (hB : ∀ c∈M.wall s, ∀ j < M.k s, (M.slope c j : ZMod (M.p c)) ≠ 0)
    (hr : ∀ c<z,c∈M.wall t → c∈M.wall s → ∀ i<M.k t, ∀ j<M.k s, RootTwo M c i j) :
    (M.pairs n t s keep).card * M.den t * truncDen M s z ≤
      (M.k t * M.k s)*(Y + M.U z)*(8 ^ (M.wall t).card) := by
  rw [←truncDen_all M htz]
  have hc := count_pairs M (n:=n) hY hA hB hr
  refine (Nat.mul_le_mul_right (truncDen M s z) (Nat.mul_le_mul_right (truncDen M t z) hc)).trans ?_
  have hp : (∏ c∈range z,dcap M t s c)*truncDen M t z*truncDen M s z =
      (∏ c∈range z,M.rad c)*8^(range z∩(M.wall t∩M.wall s)).card := by
    simp only [truncDen,←prod_mul_distrib,cap_id]
    rw [prod_mul_distrib]
    congr 1
    simp only [prod_ite_mem,prod_const]
  have hcard : (range z∩(M.wall t∩M.wall s)).card≤(M.wall t).card :=
      card_le_card (fun _ h => (mem_inter.mp (mem_inter.mp h).2).1)
  have hnum : (Y / M.U z + 1)*M.U z ≤ Y + M.U z := by
    rw [Nat.add_mul, Nat.one_mul]; gcongr; exact Nat.div_mul_le_self ..
  calc
    _ = (M.k t * M.k s) * ((Y/M.U z+1)*M.seed) * ((∏ c∈range z,dcap M t s c)*truncDen M t z*truncDen M s z) := by ring
    _ = (M.k t*M.k s)*((Y/M.U z+1)*M.U z)*8^(range z∩(M.wall t∩M.wall s)).card := by rw [hp, U_eq_prod_rad M z]; ring
    _ ≤ _ := by gcongr; norm_num

end Erdos66.Roll.RemoteMass
