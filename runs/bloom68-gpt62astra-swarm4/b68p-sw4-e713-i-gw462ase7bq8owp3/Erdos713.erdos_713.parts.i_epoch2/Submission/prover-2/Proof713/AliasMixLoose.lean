import Submission.Proof713.AliasMixCut
import Submission.Proof713.AliasMixTransfer

/-! Many actual path/anchor assignments simultaneously realize all seven loose
sockets. Start with independent root labels, then expose the six lines and
conditionally choose the seven anchors. -/
open SimpleGraph Finset Function
open scoped Classical
noncomputable section
namespace Erdos713.AliasLow
open Erdos713.Seq Alias
variable {V : Type*} [Fintype V]

def socket (G : SimpleGraph V) (δ : ℝ) (a x : V) := a ≠ x ∧ cd G a x = 2 ∧
    ∃ w ∈ common G a x, ∃ s ∈ common G a x, w ≠ s ∧
      δ*Real.sqrt (nv V) < ((nbr G w \ nbr G s).card : ℝ)

def options (G : SimpleGraph V) (δ : ℝ) (x : V) : Finset V := univ.filter (fun a => socket G δ a x)

def rich (G : SimpleGraph V) (δ : ℝ) (D t : ℕ) := univ.filter fun x => 2*D*t ≤ (options G δ x).card

lemma sum_options (G : SimpleGraph V) (δ : ℝ) : ∑ x, (options G δ x).card = loose G δ := by
  unfold loose options; simp only [card_eq_sum_ones,sum_filter,Fintype.sum_prod_type]
  unfold socket nv; rw [sum_comm]; simp only [sum_const,smul_eq_mul,mul_one]
  apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
  split <;> rfl

lemma rich_card (G : SimpleGraph V) (δ : ℝ) {D t : ℕ} (hn : 0 < nv V)
    (h : (2*t^2+2*D*t)*nv V ≤ loose G δ) : 2*t^2 ≤ (rich G δ D t).card := by
  have p (x : V) : (options G δ x).card ≤ (if x ∈ rich G δ D t then nv V else 0) + 2*D*t := by
    by_cases hx : x ∈ rich G δ D t
    · simp only [hx,if_true]; exact (card_le_univ _).trans (Nat.le_add_right ..)
    · have hn' : ¬2*D*t ≤ (options G δ x).card := fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩)
      simp [hx]; omega
  have s := sum_le_sum (s := univ) fun x _ => p x
  simp only [sum_options,sum_add_distrib,←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
    card_univ,smul_eq_mul] at s
  apply Nat.le_of_mul_le_mul_right (c := nv V) _ hn
  unfold nv at *; nlinarith only [h.trans s]

/-- The four unexposed root coordinates can be filled arbitrarily. -/
private lemma iid3 {W : Type*} [Fintype W] (E : Finset (I → W)) (r : Three I)
    (hr : (univ \ ({r.1,r.2.1,r.2.2} : Finset I)).card = 4) (B : Finset (Three W))
    (h : ∀ f ∈ E, at3 r f ∈ B) : E.card ≤ (nv W)^4 * B.card := by
  apply card_le_mul_card_image_of_maps_to h; intro z _
  let A := univ \ ({r.1,r.2.1,r.2.2} : Finset I)
  let F := E.filter fun f => at3 r f = z
  let proj (f : I → W) (i : ↥A) := f i
  have inj : Set.InjOn proj F := by
    intro f hf g hg hfg; ext i
    by_cases hi : i ∈ A
    · exact congrFun hfg ⟨i,hi⟩
    · have e := (mem_filter.mp hf).2.trans (mem_filter.mp hg).2.symm
      change at3 r f = at3 r g at e
      simp only [A,mem_sdiff,mem_univ,true_and,not_not,mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl
      · exact congrArg Prod.fst e
      · exact congrArg (fun w => w.2.1) e
      · exact congrArg (fun w => w.2.2) e
  have hh := card_le_card_of_injOn proj (t := univ) (fun _ _ => mem_univ _) inj
  simpa only [card_univ,Fintype.card_fun,Fintype.card_coe,A,hr] using hh

def childI : Fin 6 → I := ![1,0,6,5,4,3]

def rowRoots (j : Fin 6) : Three I := (anchor (rowNo j),parent (rowNo j),childI j)

theorem childI_spec : ∀ j, child (rowNo j) = some (childI j) := by decide
private theorem root_slots : ∀ j, (univ \ ({(rowRoots j).1,(rowRoots j).2.1,(rowRoots j).2.2} : Finset I)).card = 4 := by decide

def blocked (G : SimpleGraph V) (δ : ℝ) (t : ℕ) (x : V) : Finset (V × V) :=
  badPairs G ∪ (scarce G (options G δ x) t).biUnion (fun M => nbr G M ×ˢ nbr G M)

private lemma blocked_size (G : SimpleGraph V) (δ : ℝ) {D t q : ℕ} (hd : ∀ v, (nbr G v).card ≤ D)
    (hD : D ≤ q*t) (h₀ : 0 < t) (hn : t^2 ≤ nv V) {x : V} (hx : x ∈ rich G δ D t) :
    (blocked G δ t x).card ≤ (1+12*q^2)*defect G := by
  have hs := scarce_bound G hd (options G δ x) t ((pow_pos h₀ 2).trans_le hn) (mem_filter.mp hx).2 hn
  have hp (M : V) : (nbr G M ×ˢ nbr G M).card ≤ (q*t)^2 := by
    rw [card_product, sq]; exact Nat.mul_le_mul ((hd _).trans hD) ((hd _).trans hD)
  have hh := card_biUnion_le (s := scarce G (options G δ x) t) (t := fun M => nbr G M ×ˢ nbr G M)
  have hz := hh.trans (sum_le_sum (s := scarce G (options G δ x) t) fun M _ => hp M)
  simp only [sum_const,smul_eq_mul] at hz
  have hq := Nat.mul_le_mul_left (q^2) hs
  apply (card_union_le ..).trans
  nlinarith only [hq,hz,defect_spec G,Nat.zero_le (∑ e ∈ badPairs G, cd G e.1 e.2)]

private def badRoots (G : SimpleGraph V) (δ : ℝ) (D t : ℕ) : Finset (Three V) :=
  (rich G δ D t).biUnion (fun x => ({x} : Finset V) ×ˢ blocked G δ t x)

private def safeRoots (G : SimpleGraph V) (δ : ℝ) (D t : ℕ) : Finset (I → V) :=
  (Fintype.piFinset fun _ => rich G δ D t).filter fun f => ¬∃ j, at3 (rowRoots j) f ∈ badRoots G δ D t

private lemma seed_bound (G : SimpleGraph V) (δ : ℝ) {D t q : ℕ} (hd : ∀ v, (nbr G v).card ≤ D)
    (hD : D ≤ q*t) (h₀ : 0 < t) (hn : t^2 ≤ nv V)
    (hm : (2*t^2+2*D*t)*nv V ≤ loose G δ)
    (he : 6*(nv V)^5*((1+12*q^2)*defect G) ≤ t^14) : t^14 ≤ (safeRoots G δ D t).card := by
  let R := rich G δ D t
  let E := Fintype.piFinset fun _ : I => R
  let B := badRoots G δ D t
  let C := (1+12*q^2)*defect G
  have hB : B.card ≤ nv V * C := calc
    _ ≤ ∑ x ∈ R, (({x} : Finset V) ×ˢ blocked G δ t x).card := card_biUnion_le
    _ ≤ ∑ _x ∈ R, C := sum_le_sum fun x hx => by simpa using blocked_size G δ hd hD h₀ hn hx
    _ ≤ _ := by simpa using Nat.mul_le_mul_right C (card_le_univ R)
  let hit (j : Fin 6) (f : I → V) := at3 (rowRoots j) f ∈ B
  have hb (j : Fin 6) : (E.filter (hit j)).card ≤ (nv V)^4*(nv V*C) :=
    (iid3 _ _ (root_slots j) B fun f hf => (mem_filter.mp hf).2).trans (Nat.mul_le_mul_left _ hB)
  have hh := count_tests E hit _ hb
  have h₁ := card_filter_add_card_filter_not (s := E) (fun f => ∃ j, hit j f)
  change _ + (safeRoots G δ D t).card = E.card at h₁
  have hc : E.card = R.card^7 := by simp [E,Fintype.card_piFinset,I]
  have hr := rich_card G δ ((pow_pos h₀ 2).trans_le hn) hm
  change 2*t^2 ≤ R.card at hr
  have h₂ := Nat.pow_le_pow_left hr 7
  rw [←hc] at h₂; rw [Fintype.card_fin] at hh
  have hlim : (E.filter fun f => ∃ j, hit j f).card ≤ t^14 := hh.trans (by dsimp [C]; nlinarith only [he])
  nlinarith only [hlim,h₁,h₂]

def scaffold (G : SimpleGraph V) (δ : ℝ) : Finset (Role → V) :=
  univ.filter fun f => Fits Role.near G f ∧ ∀ i, socket G δ (f (.a i)) (f (.x i))

def aRow : I → Option (Fin 6) := ![some 2,some 4,some 0,some 3,some 1,none,some 5]
private theorem aRow_anchor : ∀ j : Fin 6, aRow (anchor (rowNo j)) = some j := by decide
private theorem aRow_some : ∀ i j, aRow i = some j → i = anchor (rowNo j) := by decide
private theorem aRow_none : ∀ i, aRow i = none ↔ i = 5 := by decide
private theorem near_kinds : ∀ i j : Role, i ∈ Role.near j → (∃ l, i = .m l) ∨ ∃ l, j = .m l := by decide

/-- Lower bound counts all 20 actual labels (including the isolated seventh anchor). -/
theorem scaffold_lower (G : SimpleGraph V) (δ : ℝ) {D t q : ℕ} (hd : ∀ v, (nbr G v).card ≤ D)
    (hD : D ≤ q*t) (h₀ : 0 < t) (ht : t^2 ≤ nv V) (htD : t ≤ D)
    (hm : (2*t^2+2*D*t)*nv V ≤ loose G δ)
    (he : 6*(nv V)^5*((1+12*q^2)*defect G) ≤ t^14) : t^22 ≤ (scaffold G δ).card := by
  let R := safeRoots G δ D t
  let roots (f : Role → V) (i : I) := f (.x i)
  let E := (scaffold G δ).filter fun f => roots f ∈ R
  have hfib (x : I → V) (hx : x ∈ R) : t^8 ≤ (E.filter fun f => roots f = x).card := by
    obtain ⟨hr,hgood⟩ := mem_filter.mp hx
    have richx (i : I) : x i ∈ rich G δ D t := Fintype.mem_piFinset.mp hr i
    have safe (j : Fin 6) : (x (parent (rowNo j)),x (childI j)) ∉ blocked G δ t (x (anchor (rowNo j))) := by
      intro h; apply hgood; exact ⟨j,mem_biUnion.mpr ⟨_,richx _,mem_product.mpr ⟨mem_singleton_self _,h⟩⟩⟩
    have get (j : Fin 6) : ∃ M ∈ common G (x (parent (rowNo j))) (x (childI j)),
        t ≤ (nbr G M ∩ options G δ (x (anchor (rowNo j)))).card := by
      have h := safe j; unfold blocked at h
      have good := not_or.mp (fun e => h (mem_union.mpr e))
      have hc : cd G (x (parent (rowNo j))) (x (childI j)) = 2 :=
        by_contra fun e => good.1 (mem_badPairs.mpr (Or.inr e))
      obtain ⟨M,hM⟩ := card_pos.mp (show 0 < (common G (x (parent (rowNo j))) (x (childI j))).card by change 0 < cd G _ _; omega)
      refine ⟨M,hM,le_of_not_gt fun hM' => good.2 ?_⟩
      exact mem_biUnion.mpr ⟨M,mem_filter.mpr ⟨mem_univ _,hM'⟩,mem_product.mpr
        ⟨mem_nbr.mpr (mem_common.mp hM).1.symm,mem_nbr.mpr (mem_common.mp hM).2.symm⟩⟩
    choose M hm₁ hm₂ using get
    let A (i : I) : Finset V := match aRow i with
      | none => options G δ (x i)
      | some j => nbr G (M j) ∩ options G δ (x i)
    let pack (a : I → V) : Role → V := fun v => match v with
      | .x i => x i | .a i => a i | .m j => M j
    have hit {a : I → V} (ha : a ∈ Fintype.piFinset A) (i : I) := Fintype.mem_piFinset.mp ha i
    have fits {a : I → V} (ha : a ∈ Fintype.piFinset A) : Fits Role.near G (pack a) := by
      have hOn (j : Fin 6) (p : Role) (hp : p ∈ Role.near (.m j)) : G.Adj (pack a p) (M j) := by
        rcases (Role.near_row _ _).mp hp with rfl|rfl|⟨i,hi,rfl⟩
        · have h := hit ha (anchor (rowNo j)); simp only [A,aRow_anchor] at h
          exact (mem_nbr.mp (mem_inter.mp h).1).symm
        · exact (mem_common.mp (hm₁ j)).1
        · rw [childI_spec] at hi; cases Option.some.inj hi; exact (mem_common.mp (hm₁ j)).2
      intro v p h; rcases near_kinds _ _ h with ⟨l,rfl⟩|⟨l,rfl⟩
      · exact (hOn l v ((Role.near_symm _ _).mp h)).symm
      · exact hOn l _ h
    have hmapp (a : I → V) (ha : a ∈ Fintype.piFinset A) : pack a ∈ E.filter (fun f => roots f = x) := by
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fits ha,?_⟩,hx⟩,rfl⟩
      intro i; have hh := hit ha i
      cases h : aRow i with
      | none => exact (mem_filter.mp (by simpa [A,h] using hh : a i ∈ options G δ (x i))).2
      | some j => exact (mem_filter.mp (mem_inter.mp (by simpa [A,h] using hh : a i ∈ nbr G (M j) ∩ options G δ (x i))).2).2
    have hmap := card_le_card_of_injOn pack hmapp (fun _ _ _ _ e => funext (fun i => congrFun e (.a i)))
    apply le_trans _ hmap; rw [Fintype.card_piFinset]
    have b (i : I) : (if i=5 then t*t else t) ≤ (A i).card := by
      cases h : aRow i with
      | none => rw [(aRow_none i).mp h,if_pos rfl]; have hh := (mem_filter.mp (richx 5)).2
                simpa [A,show aRow 5 = none by decide] using (show t*t ≤ (options G δ (x 5)).card by nlinarith only [hh,Nat.mul_le_mul_right t htD])
      | some j => have hi := aRow_some _ _ h
                  have hn : i ≠ 5 := fun e => by rw [e,show aRow 5 = none by decide] at h; contradiction
                  simpa [A,h,hn,←hi] using hm₂ j
    have bp : (∏ i : I, if i=5 then t*t else t) = t^8 := by
      calc _ = ∏ i : I, t*(if i=5 then t else 1) := prod_congr rfl fun i _ => by split <;> simp_all
           _ = _ := by rw [prod_mul_distrib]; simp only [prod_const,card_univ,I,Fintype.card_fin,
                         Fintype.prod_ite_eq']; ring
    exact bp ▸ prod_le_prod' (s := univ) (fun i _ => b i)
  have hb := mul_card_image_le_card_of_maps_to (f := roots) (s := E) (t := R)
    (fun _ hf => (mem_filter.mp hf).2) (t^8) hfib
  have h := Nat.mul_le_mul_left (t^8) (seed_bound G δ hd hD h₀ ht hm he)
  calc t^22 = t^8 * t^14 := by ring
       _ ≤ _ := h.trans (hb.trans (card_filter_le ..))

end Erdos713.AliasLow
