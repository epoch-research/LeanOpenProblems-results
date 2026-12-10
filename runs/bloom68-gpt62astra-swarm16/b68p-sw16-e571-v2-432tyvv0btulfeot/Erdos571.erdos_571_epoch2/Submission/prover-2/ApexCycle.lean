import Submission.ApexWords
import Submission.ApexClique

/-! # Opposite vertices of an almost-injective cycle system -/

namespace Erdos571.Apex
open SimpleGraph Function Finset Fintype
open scoped Classical
variable {V : Type*}

/-- Robustly connected endpoints admit a simple path avoiding any prescribed bounded set of
vertices internally. -/
def Robust (G : SimpleGraph V) (s M : ℕ) (u v : V) :=
  ∀ S : Finset V, S.card ≤ M → ∃ p : Path G s u v, Injective p.val ∧
    ∀ i : Fin (s+1), 0 < i.val → i.val < s → p.val i ∉ S

/-- Two distinct stars with mutually robust leaf pairs. -/
structure Ports (G : SimpleGraph V) (s h M : ℕ) where
  zL : V
  zR : V
  left : Fin h → V
  right : Fin h → V
  ne_anchors : zL ≠ zR
  injL : Injective left
  injR : Injective right
  ne_lr : ∀ i j, left i ≠ right j
  left_ne_L : ∀ i, left i ≠ zL
  left_ne_R : ∀ i, left i ≠ zR
  right_ne_L : ∀ i, right i ≠ zL
  right_ne_R : ∀ i, right i ≠ zR
  adjL : ∀ i, G.Adj zL (left i)
  adjR : ∀ i, G.Adj zR (right i)
  rich : ∀ i j, Robust G s M (left i) (right j)

/-- If a pair of equal labels certifies a conflict, at least a fixed fraction of pairs conflict. -/
private lemma equal_label_bound {P L : Type*} [Fintype P] [Fintype L] [Nonempty L]
    (κ : P → L) (r : P → P → Prop) (hr : ∀ p q, κ p = κ q → r p q) :
    (card P)^2 ≤ (card L)^2 * (univ.filter (fun pq : P × P => r pq.1 pq.2)).card := by
  classical
  let f (l : L) := univ.filter fun p => κ p = l
  obtain ⟨l, -, hl⟩ := univ.exists_max_image (fun l => (f l).card) univ_nonempty
  have hsz : card P ≤ card L * (f l).card := calc
    _ = ∑ j, (f j).card := by simpa [f] using (sum_card_fiberwise_eq_card_filter (univ : Finset P) univ κ).symm
    _ ≤ _ := by simpa using sum_le_card_nsmul (univ : Finset L) (fun l => (f l).card) ((f l).card) hl
  have hb : (f l).card ^ 2 ≤ (univ.filter (fun pq : P × P => r pq.1 pq.2)).card := by
    rw [pow_two, ← card_product]
    apply card_le_card
    intro uv huv
    obtain ⟨hp,hq⟩ := mem_product.mp huv
    exact mem_filter.mpr ⟨mem_univ _, hr _ _ ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)⟩
  calc
    _ ≤ (card L * (f l).card)^2 := Nat.pow_le_pow_left hsz _
    _ ≤ _ := by rw [mul_pow]; gcongr

variable {G : SimpleGraph V} {s M : ℕ}

/-- If a root pair has no robust family, each pair of paths with equal witness labels is singular. -/
private lemma nonrobust_bound [Fintype V] {u v : V} (h : ¬ Robust G s M u v) :
    card (Path G s u v)^2 ≤ (M+1)^2 * (univ.filter (fun pq : Path G s u v × Path G s u v => ¬ Clean pq.1 pq.2)).card := by
  classical
  unfold Robust at h
  push Not at h
  obtain ⟨S,hS,h⟩ := h
  choose i hi using h
  let κ (p : Path G s u v) : Option S := if hp : Injective p.val then
    some ⟨p.val (i p hp), (hi p hp).2.2⟩ else none
  have hc (p q : Path G s u v) (he : κ p = κ q) : ¬ Clean p q := by
    intro hg
    exact hg.2.2 (i p hg.1) (i q hg.2.1) (hi p hg.1).1 (hi p hg.1).2.1 (by simpa [κ, hg.1, hg.2.1] using he)
  have hh := equal_label_bound κ (fun p q => ¬ Clean p q) hc
  have hcard : card (Option S) ≤ M + 1 := by simpa using Nat.add_le_add_right hS 1
  convert! hh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcard 2))

/-- Counting all half-walk pairs over nonrobust antipodes by summing over fibers. -/
private lemma nonrobust_count [Fintype V] (G : SimpleGraph V) (s M : ℕ) :
    (univ.filter (fun c : Cycles G s => ¬ Robust G s M c.1.1 c.1.2)).card ≤
        (M+1)^2 * (univ.filter (fun c : Cycles G s => ¬ Clean c.2.1 c.2.2)).card := by
  classical
  rw [card_filter, Fintype.sum_sigma, card_filter, Fintype.sum_sigma, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← card_filter]
  by_cases h : Robust G s M a.1 a.2
  · simp [h]
  · simp only [h, not_false_eq_true, filter_true, card_univ, Fintype.card_prod, ← pow_two, ← card_filter]
    exact nonrobust_bound h


/-- Locations adjacent to the two branch vertices of a half-walk. -/
def firstPort (hs : 2 ≤ s) : Fin (s+1) := ⟨1, by omega⟩
def lastPort (hs : 2 ≤ s) : Fin (s+1) := ⟨s-1, by omega⟩

def Cross {u v : V} (hs : 2 ≤ s) (M : ℕ) (p q : Path G s u v) : Prop :=
  Robust G s M (p.1 (firstPort hs)) (q.1 (lastPort hs))

private def shift (hs : 0 < s) [NeZero (2*s)] : Cycles G s ≃ Cycles G s :=
  (cyclesWords hs).trans <| (rotate _).trans (cyclesWords hs).symm

private lemma shift_src (hs : 2 ≤ s) [NeZero (2*s)] (c : Cycles G s) :
    (shift (by omega) c).1.1 = c.2.1.1 (firstPort hs) := by
  have hp : 0 < s := by omega
  change joinSeq c (firstIdx hp 0 + 1) = _
  convert joinSeq_first hp c (firstPort hs) using 2
  apply Fin.ext
  rw [Fin.val_add_eq_ite]
  have h1 : (1 : Fin (2*s)).val = 1 := by change 1%(2*s)=1; exact Nat.mod_eq_of_lt (by omega)
  simp only [firstIdx,firstPort,Fin.val_zero,h1,Nat.zero_add,show ¬2*s ≤ 1 by omega,ite_false]

private lemma shift_dst (hs : 2 ≤ s) [NeZero (2*s)] (c : Cycles G s) :
    (shift (by omega) c).1.2 = c.2.2.1 (lastPort hs) := by
  have hp : 0 < s := by omega
  change joinSeq c (firstIdx hp (Fin.last s) + 1) = _
  convert joinSeq_second hp c (lastPort hs) using 2
  apply Fin.ext
  rw [Fin.val_add_eq_ite]
  have h1 : (1 : Fin (2*s)).val = 1 := by change 1%(2*s)=1; exact Nat.mod_eq_of_lt (by omega)
  simp only [firstIdx, Fin.val_last, h1, secondIdx, lastPort,show s-1≠0 by omega, ite_false, show ¬ (2*s ≤ s+1) by omega]; omega

private def swap : Cycles G s ≃ Cycles G s := Equiv.sigmaCongrRight fun _ => Equiv.prodComm ..

private lemma card_filter_comp_equiv {P Q : Type*} [Fintype P] [Fintype Q]
    (e : P ≃ Q) (f : P → Prop) (g : Q → Prop) [DecidablePred f] [DecidablePred g] (h : ∀ p, f p ↔ g (e p)) :
    (univ.filter f).card = (univ.filter g).card := by
  classical
  simp only [← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquiv e h)

private lemma cross_count [Fintype V] (hs : 2 ≤ s) (M : ℕ) :
    (univ.filter (fun c : Cycles G s => ¬ Cross hs M c.2.1 c.2.2)).card ≤
      (M+1)^2 * (univ.filter (fun c : Cycles G s => ¬ Clean c.2.1 c.2.2)).card := by
  classical
  have : NeZero (2*s) := ⟨by omega⟩
  refine le_trans (le_of_eq ?_) (nonrobust_count G s M)
  apply card_filter_comp_equiv (shift (G := G) (s := s) (by omega)); intro c
  simp only [Cross, shift_src hs, shift_dst hs]

private def Bad {u v : V} (hs : 2 ≤ s) (M : ℕ) (p q : Path G s u v) : Prop :=
  ¬Clean p q ∨ ¬Cross hs M p q ∨ ¬Cross hs M q p

private lemma bad_count [Fintype V] (hs : 2 ≤ s) (M : ℕ) :
    (univ.filter (fun c : Cycles G s => Bad hs M c.2.1 c.2.2)).card ≤
      (1+2*(M+1)^2) * (univ.filter (fun c : Cycles G s => ¬Clean c.2.1 c.2.2)).card := by
  classical
  let a := (univ.filter (fun c : Cycles G s => ¬ Clean c.2.1 c.2.2))
  let b := (univ.filter (fun c : Cycles G s => ¬ Cross hs M c.2.1 c.2.2))
  let b' := (univ.filter (fun c : Cycles G s => ¬ Cross hs M c.2.2 c.2.1))
  have hcmp : b'.card = b.card := card_filter_comp_equiv (swap (G := G) (s := s))
      (fun c => ¬ Cross hs M c.2.2 c.2.1) (fun c => ¬ Cross hs M c.2.1 c.2.2) (fun _ => Iff.rfl)
  have hB : b.card ≤ (M+1)^2 * a.card := by convert! cross_count (G := G) hs M
  change _ ≤ (1+2*(M+1)^2)*a.card
  have hba : (univ.filter (fun c : Cycles G s => Bad hs M c.2.1 c.2.2)) ⊆ a ∪ (b ∪ b') := by
    intro c hc; simpa only [a,b,b',mem_filter,mem_univ,true_and,mem_union,Bad] using (mem_filter.mp hc).2
  exact (card_le_card hba).trans <| (card_union_le ..).trans <| by
    have := card_union_le b b'; nlinarith only [this,hcmp,hB]

private theorem unclean_count [Fintype V] (hs : 0 < s) [NeZero (2*s)] :
    (univ.filter (fun c : Cycles G s => ¬ Clean c.2.1 c.2.2)).card =
    Fintype.card {w : Word G (2*s) // ¬ Injective w.1} := by
  classical
  rw [Fintype.card_subtype]
  apply card_filter_comp_equiv (cyclesWords (G := G) hs); intro c
  exact (clean_iff_injective hs c).not


/-- If only a small fraction of all closed words have repeated vertices, the graph contains
two disjoint `h`-leaf stars whose every cross pair is robust for length `s` paths. -/
theorem ports_of_few_collisions [Fintype V] (G : SimpleGraph V) (s h M : ℕ)
    (hs : 2 ≤ s) (hh : 0 < h) [NeZero (2*s)]
    (hab : ((2*h)*(1+2*(M+1)^2))*Fintype.card {w : Word G (2*s) // ¬Injective w.1} <
      Fintype.card (Word G (2*s))) : Nonempty (Ports G s h M) := by
  classical
  have hp : 0 < s := by omega
  have hcomm : 2*h * (univ.filter (fun c : Cycles G s => Bad hs M c.2.1 c.2.2)).card <
      Fintype.card (Cycles G s) := by
    rw [Fintype.card_congr (cyclesWords hp)]
    have hb := Nat.mul_le_mul_left (2*h) (bad_count (G := G) hs M)
    rw [unclean_count hp, ← mul_assoc] at hb
    exact hb.trans_lt hab
  obtain ⟨a, hpair⟩ : ∃ a : V × V, 2*h * Fintype.card {pq : Path G s a.1 a.2 ×
      Path G s a.1 a.2 // Bad hs M pq.1 pq.2} < Fintype.card (Path G s a.1 a.2)^2 := by
    by_contra! hfail
    suffices hn : Fintype.card (Cycles G s) ≤ 2*h* (univ.filter (fun c : Cycles G s => Bad hs M c.2.1 c.2.2)).card from hn.not_gt hcomm
    rw [card_filter, Fintype.sum_sigma, mul_sum, Fintype.card_sigma]; apply sum_le_sum; intro a _
    simpa only [Fintype.card_prod, ← pow_two, Fintype.card_subtype, card_filter] using hfail a
  rcases a with ⟨u,v⟩
  let B := Bad (G := G) (u := u) (v := v) hs M
  have refl (p : Path G s u v) : B p p := by
    left; intro hc; exact hc.2.2 (firstPort hs) (firstPort hs) Nat.zero_lt_one (by dsimp [firstPort]; omega) rfl
  have symm {p q : Path G s u v} (hh : B p q) : B q p := by
    rcases hh with hn | h | h
    · exact Or.inl (hn ∘ clean_symm)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  obtain ⟨w, hw⟩ := Erdos571.Apex.CliqueTools.exists_pairwise_not_of_mul_card_lt_sq B refl (@symm) (by omega : 0<2*h) (by convert! hpair)
  let l (i : Fin h) : Fin (2*h+1) := ⟨i.val, by have := i.isLt; omega⟩
  let r (i : Fin h) : Fin (2*h+1) := ⟨h+i.val, by have := i.isLt; omega⟩
  let last : Fin (2*h+1) := Fin.last _
  have ll (i j : Fin h) (hij : i ≠ j) : l i ≠ l j := fun he => hij (Fin.ext (congrArg (fun i : Fin (2*h+1) => i.val) he))
  have rr (i j : Fin h) (hij : i ≠ j) : r i ≠ r j := by
    intro he; apply hij; apply Fin.ext; have hh := congrArg Fin.val he; dsimp [r] at hh; omega
  have lr (i j : Fin h) : l i ≠ r j := by
    intro he; have hh := congrArg Fin.val he; dsimp [l,r] at hh; have := i.isLt; omega
  have nice {i j : Fin (2*h+1)} (hij : i ≠ j) : Clean (w i) (w j) := by
    by_contra hn; exact hw _ _ hij (Or.inl hn)
  have inj (i : Fin (2*h+1)) : Injective (w i).val := by
    by_cases h₀ : i = 0
    · subst i; exact (nice (i:=0) (j:=last) (by intro he; have := congrArg Fin.val he; simp [last] at this; omega)).1
    · exact (nice h₀).1
  let fp := firstPort hs
  let lp := lastPort hs
  have hfp : 0 < fp.val ∧ fp.val < s := by change 0 < 1 ∧ 1 < s; omega
  have hlp : 0 < lp.val ∧ lp.val < s := by change 0 < s-1 ∧ s-1 < s; omega
  have neU (i : Fin (2*h+1)) (k : Fin (s+1)) (hk : 0 < k.val) : (w i).1 k ≠ u := by
    intro he; have hki := inj i (he.trans (w i).prop.1.symm); have ht := congrArg Fin.val hki; simp only [Fin.val_zero] at ht; omega
  have neV (i : Fin (2*h+1)) (k : Fin (s+1)) (hk : k.val < s) : (w i).1 k ≠ v := by
    intro he; have hki := inj i (he.trans (w i).prop.2.1.symm); have ht := congrArg Fin.val hki; simp at ht; omega
  have uv : u ≠ v := by
    intro huv; exact neV last 0 hp ((w last).prop.1.trans huv)
  refine ⟨⟨u, v, fun i => (w (l i)).1 fp, fun j => (w (r j)).1 lp, uv,
    ?_, ?_, ?_, fun i => neU _ _ hfp.1, fun i => neV _ _ hfp.2,
    fun j => neU _ _ hlp.1, fun j => neV _ _ hlp.2, ?_, ?_, ?_⟩⟩
  · intro i j he; by_contra hn; exact (nice (ll _ _ hn)).2.2 _ _ hfp.1 hfp.2 he
  · intro i j he; by_contra hn; exact (nice (rr _ _ hn)).2.2 _ _ hlp.1 hlp.2 he
  · intro i j; exact (nice (lr i j)).2.2 _ _ hfp.1 hfp.2
  · intro i; have ha := (w (l i)).prop.2.2 ⟨0,hp⟩
    change G.Adj ((w (l i)).1 0) ((w (l i)).1 fp) at ha
    rwa [(w (l i)).prop.1] at ha
  · intro j
    let k : Fin s := ⟨s-1, by omega⟩
    have hlast : k.succ = Fin.last s := Fin.ext (by change s-1+1=s; omega)
    have hright := ((w (r j)).prop.2.2 k).symm
    rwa [hlast, (w (r j)).prop.2.1] at hright
  · intro i j; by_contra hn; exact hw _ _ (lr i j) (Or.inr (Or.inl hn))

end Erdos571.Apex
