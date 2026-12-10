import FormalConjecturesUtil

/-!
# Compatible witness palettes and common port pools

We count arrays of locally disjoint witness-stamps, average over all ambient colorings
and retain one array per root with the most compatible active ports.  All estimates
are finite and integral.  The constants do not depend on the ambient type.
-/

namespace Erdos713.Palette

open Finset Fintype
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Ordered arrays of eligible dummies with disjoint associated witness-stamps. -/
noncomputable def arrays (J : Type*) [Fintype J] (Z : Finset V) (S : V → Finset V) :
    Finset (J → V) :=
  univ.filter fun f ↦ (∀ j, f j ∈ Z) ∧ Pairwise (fun i j => Disjoint (S (f i)) (S (f j)))

@[simp] theorem mem_arrays {J : Type*} [Fintype J] {Z : Finset V} {S : V → Finset V}
    {f : J → V} : f ∈ arrays J Z S ↔
    (∀ j, f j ∈ Z) ∧ Pairwise (fun i j => Disjoint (S (f i)) (S (f j))) := by
  simp [arrays]

private theorem count_arrays_succ (b : ℕ) (Z : Finset V) (S : V → Finset V) :
    #(arrays (Fin (b+1)) Z S) =
      ∑ z ∈ Z, #(arrays (Fin b) (Z.filter (fun y ↦ Disjoint (S z) (S y))) S) := by
  let T (z : V) := arrays (Fin b) (Z.filter (fun y ↦ Disjoint (S z) (S y))) S
  have cons_iff (z : V) (f : Fin b → V) : Fin.cons z f ∈ arrays (Fin (b+1)) Z S ↔
      z ∈ Z ∧ f ∈ T z := by
    simp only [T, mem_arrays, Fin.forall_fin_succ, pairwise_fin_succ_iff, Fin.cons_zero,
      Fin.cons_succ, mem_filter]
    constructor
    · intro ⟨⟨hz, hf⟩, _, hs, hd⟩
      exact ⟨hz, fun i => ⟨hf i, hs i⟩, hd⟩
    · intro ⟨hz, hf, hd⟩
      exact ⟨⟨hz, fun i => (hf i).1⟩, fun i => (hf i).2.symm, fun i => (hf i).2, hd⟩
  change _ = ∑ z ∈ Z, #(T z)
  rw [← card_sigma]
  refine card_bij' (fun f _ => ⟨f 0, Fin.tail f⟩) (fun p _ => Fin.cons p.1 p.2) ?_ ?_
    (fun f _ => Fin.cons_self_tail f) (fun p _ => by simp)
  · intro f hf
    rw [mem_sigma, ← cons_iff, Fin.cons_self_tail]
    exact hf
  · intro p hp
    exact (cons_iff ..).2 (mem_sigma.1 hp)

omit [Fintype V] in
private theorem disjoint_loss (Z : Finset V) (S : V → Finset V) (A : Finset V) {μ : ℕ}
    (hμ : ∀ w, #(Z.filter fun z ↦ w ∈ S z) ≤ μ) :
    #Z ≤ #(Z.filter fun z ↦ Disjoint A (S z)) + #A * μ := by
  have hbad : Z.filter (fun z ↦ ¬Disjoint A (S z)) ⊆ A.biUnion (fun w => Z.filter (fun z ↦ w ∈ S z)) := by
    intro z hz
    obtain ⟨hz, h⟩ := mem_filter.1 hz
    obtain ⟨w, hw, hwz⟩ := not_disjoint_iff.1 h
    exact mem_biUnion.2 ⟨w, hw, mem_filter.2 ⟨hz, hwz⟩⟩
  have h := (card_le_card hbad).trans <| card_biUnion_le.trans <|
    sum_le_sum (g := fun _ => μ) (fun w _ ↦ hμ w)
  calc
    #Z = _ := (card_filter_add_card_filter_not (s := Z) (fun z ↦ Disjoint A (S z))).symm
    _ ≤ _ := by simpa using Nat.add_le_add_left h #(Z.filter fun z ↦ Disjoint A (S z))

private theorem count_fin_arrays (b : ℕ) (Z : Finset V) (S : V → Finset V) (k L μ : ℕ)
    (hZ : k + b * L * μ ≤ #Z) (hL : ∀ z ∈ Z, #(S z) ≤ L)
    (hμ : ∀ w, #(Z.filter fun z ↦ w ∈ S z) ≤ μ) : k^b ≤ #(arrays (Fin b) Z S) := by
  induction b generalizing Z with
  | zero =>
    have h : arrays (Fin 0) Z S = univ := by
      ext f; simp only [mem_arrays, mem_univ, iff_true]; exact ⟨fun i => i.elim0, Subsingleton.pairwise⟩
    simp [h]
  | succ b ih =>
    rw [count_arrays_succ]
    have hext (z : V) (hz : z ∈ Z) :=
      disjoint_loss Z S (S z) hμ
    have h1 (z : V) (hz : z ∈ Z) : k^b ≤ #(arrays (Fin b)
        (Z.filter (fun y => Disjoint (S z) (S y))) S) := by
      apply ih
      · have h := hext z hz
        have hl := Nat.mul_le_mul_right μ (hL z hz)
        simp only [Nat.succ_mul, Nat.add_mul] at hZ
        omega
      · intro y hy; exact hL _ (mem_filter.1 hy).1
      · intro w; apply le_trans _ (hμ w)
        exact card_le_card fun _ hy => mem_filter.2 ⟨(mem_filter.1 (mem_filter.1 hy).1).1,(mem_filter.1 hy).2⟩
    calc
      k ^ (b+1) = k * k^b := by rw [pow_succ'];
      _ ≤ #Z * k^b := by gcongr; omega
      _ ≤ _ := by simpa using sum_le_sum (s := Z) h1

/-- Greedily choose an ordered array, with at least `k` choices at each slot. -/
theorem count_arrays (J : Type*) [Fintype J] (Z : Finset V) (S : V → Finset V) (k L μ : ℕ)
    (hZ : k + Fintype.card J * L * μ ≤ #Z) (hL : ∀ z ∈ Z, #(S z) ≤ L)
    (hμ : ∀ w, #(Z.filter fun z ↦ w ∈ S z) ≤ μ) :
    k ^ Fintype.card J ≤ #(arrays J Z S) := by
  let e := Fintype.equivFin J
  apply (count_fin_arrays (Fintype.card J) Z S k L μ hZ hL hμ).trans
  apply card_le_card_of_injOn (fun f => f ∘ e)
  · intro f hf; obtain ⟨hf, h⟩ := mem_arrays.1 hf
    exact mem_arrays.2 ⟨fun j => hf (e j), fun _ _ hi => h (e.injective.ne hi)⟩
  · intro f _ g _ h; exact e.surjective.injective_comp_right h

/-- Number of restrictions to a prescribed assignment on a finite set. -/
theorem agreement_count {C : Type*} [Fintype C] (R : Finset V) (wish : V → C) :
    #(univ.filter fun c : V → C => ∀ w ∈ R, c w = wish w) =
    Fintype.card C ^ (Fintype.card V - #R) := by
  have h : univ.filter (fun c : V → C => ∀ w ∈ R, c w = wish w) =
      Fintype.piFinset (fun w => if w ∈ R then {wish w} else univ) := by
    ext c; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hc w; split_ifs with hw
      · exact mem_singleton.2 (hc w hw)
      · exact mem_univ _
    · intro hc w hw; simpa [hw] using hc w
  rw [h, Fintype.card_piFinset]
  simp only [apply_ite Finset.card, card_singleton, card_univ, prod_ite]
  simp [show univ.filter (fun w : V => w ∉ R) = Rᶜ by ext; simp, Finset.card_compl]

/-- Double-count a colored family of configurations: each template has a coloring
which works even after arbitrary changes outside at most `b` vertices. -/
theorem choose_coloring {C T : Type*} [Fintype C] [Nonempty C] (A : Finset T)
    (ok : T → (V → C) → Prop) (b : ℕ)
    (h : ∀ t ∈ A, ∃ (R : Finset V) (wish : V → C), #R ≤ b ∧
      ∀ c, (∀ w ∈ R, c w = wish w) → ok t c) :
    ∃ c, #A ≤ Fintype.card C^b * #(A.filter fun t => ok t c) := by
  let n := Fintype.card (V → C)
  let k := Fintype.card C ^ b
  have hc0 := Fintype.card_pos (α := C)
  have ht (t : T) (ht : t ∈ A) : n ≤ k * #(univ.filter (ok t)) := by
    obtain ⟨R, wish, hbd, hw⟩ := h t ht
    have hsub : (univ.filter (fun c : V → C => ∀ w ∈ R, c w = wish w)) ⊆ univ.filter (ok t) := by
      intro c hc; exact mem_filter.2 ⟨mem_univ _, hw c (mem_filter.1 hc).2⟩
    have ha := card_le_card hsub
    rw [agreement_count] at ha
    have he := card_le_univ R
    calc
      n = Fintype.card C ^ (#R + (Fintype.card V - #R)) := by
        simp [n, Nat.add_sub_of_le he]
      _ = Fintype.card C ^ #R * Fintype.card C ^ (Fintype.card V - #R) := pow_add ..
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right hc0 hbd) ha
  let cnt (c : V → C) := #(A.filter (fun t => ok t c))
  obtain ⟨c, _, hmax⟩ := exists_max_image univ cnt univ_nonempty
  refine ⟨c, Nat.le_of_mul_le_mul_left (c := n) ?_ (Fintype.card_pos (α := V → C))⟩
  change n * #A ≤ n * (k * cnt c)
  calc
    n * #A = ∑ _t ∈ A, n := by simp [mul_comm]
    _ ≤ ∑ t ∈ A, k * #(univ.filter (ok t)) := Finset.sum_le_sum ht
    _ = k * (∑ col : V → C, cnt col) := by
      rw [← Finset.mul_sum]; congr 1; simp only [cnt, card_filter]; rw [Finset.sum_comm]
    _ ≤ k * (∑ _col : V → C, cnt c) := by
      exact Nat.mul_le_mul_left k <| Finset.sum_le_sum fun col _ => hmax col (mem_univ _)
    _ = n * (k * cnt c) := by simp [n]; ring

variable {J C : Type*} [Fintype J] [Fintype C]

/-- The root and active port get their prescribed colors, as does every member of
every slot's stamp. `want` may distinguish the dummy itself from its witnesses. -/
def Colored (a x : V) (stamp : J → Finset V) (root active : C) (want : J → V → C)
    (c : V → C) : Prop := c a = root ∧ c x = active ∧
  ∀ j w, w ∈ stamp j → c w = want j w

omit [Fintype V] [Fintype C] in
private lemma prescribe_stamps (a x : V) (S : J → Finset V) (root active : C) (want : J → V → C)
    (hax : a ≠ x) (ha : ∀ j, a ∉ S j) (hx : ∀ j, x ∉ S j)
    (hd : Pairwise fun i j => Disjoint (S i) (S j)) {L : ℕ} (hL : ∀ j, #(S j) ≤ L) :
    ∃ (R : Finset V) (wish : V → C), #R ≤ Fintype.card J * L + 2 ∧
      ∀ c, (∀ w ∈ R, c w = wish w) → Colored a x S root active want c := by
  let U := univ.biUnion S
  let R := insert a (insert x U)
  let wish (w : V) := if w = a then root else if w = x then active else
    if h : ∃ j, w ∈ S j then want h.choose w else root
  have hU : #U ≤ Fintype.card J * L := by
    calc
      #U ≤ ∑ j, #(S j) := card_biUnion_le
      _ ≤ ∑ _j : J, L := Finset.sum_le_sum fun j _ => hL j
      _ = _ := by simp
  refine ⟨R, wish, le_trans (card_insert_le ..) ?_, ?_⟩
  · have hi := card_insert_le x U; omega
  · intro c hc
    refine ⟨(hc _ (mem_insert_self ..)).trans (by simp [wish]),
      (hc _ (mem_insert_of_mem (mem_insert_self ..))).trans (by simp [wish, hax.symm]), ?_⟩
    intro j w hw
    have hu : w ∈ U := mem_biUnion.2 ⟨j, mem_univ _, hw⟩
    have hw₁ : w ≠ a := fun h => ha j (h ▸ hw)
    have hw₂ : w ≠ x := fun h => hx j (h ▸ hw)
    have hej : ∃ i, w ∈ S i := ⟨j, hw⟩
    have heq : hej.choose = j := by
      by_contra hne
      exact disjoint_left.1 (hd hne) hej.choose_spec hw
    simpa only [wish, if_neg hw₁, if_neg hw₂, dif_pos hej, heq] using
      hc w (mem_insert_of_mem (mem_insert_of_mem hu))

/-- Main finite extraction. `X a` lists active candidates at anchor `a`. Each `x`
can use dummies in `Z a x ⊆ N a`, with a stamp `S a x z` of at most `L` objects
(on application, the dummy `z` together with its selected witnesses). `μ` bounds
the load of any object across candidate stamps per root and port. A single ambient
coloring `c` and a common array `d a` for *all* active ports in `U a` are chosen.
The density constant `card C^(card J * L + 2)` is independent of `μ`. -/
theorem choose_pools [Nonempty V] [Nonempty C] (N X : V → Finset V) (Z : V → V → Finset V)
    (S : V → V → V → Finset V) (D k L μ : ℕ) (root active : C) (target : J → V → V → C)
    (hD : ∀ a, #(N a) ≤ D) (hN : ∀ a x, x ∈ X a → Z a x ⊆ N a)
    (hdens : ∀ a x, x ∈ X a → k + Fintype.card J * L * μ ≤ #(Z a x))
    (hload : ∀ a x, x ∈ X a → ∀ w, #((Z a x).filter fun z => w ∈ S a x z) ≤ μ)
    (hsize : ∀ a x, x ∈ X a → ∀ z ∈ Z a x, #(S a x z) ≤ L)
    (hhead : ∀ a x, x ∈ X a → a ≠ x)
    (hex : ∀ a x, x ∈ X a → ∀ z ∈ Z a x, a ∉ S a x z ∧ x ∉ S a x z) :
    ∃ (c : V → C) (d : V → J → V) (U : V → Finset V),
      (∑ a, #(X a)) * k^(Fintype.card J) ≤
        (Fintype.card C)^(Fintype.card J * L + 2) * D^(Fintype.card J) * (∑ a, #(U a)) ∧
      ∀ a x, x ∈ U a → x ∈ X a ∧ d a ∈ arrays J (Z a x) (S a x) ∧
        Colored a x (fun j => S a x (d a j)) root active (fun j => target j (d a j)) c := by
  let F a x := arrays J (Z a x) (S a x)
  let T := univ.sigma (fun a => (X a).sigma (fun x => F a x))
  let ok (t : (_a : V) × (_x : V) × (J → V)) := Colored t.1 t.2.1
    (fun j => S t.1 t.2.1 (t.2.2 j)) root active (fun j => target j (t.2.2 j))
  let p := (Fintype.card C)^(Fintype.card J * L + 2)
  have htemp : (∑ a, #(X a)) * k^(Fintype.card J) ≤ #T := by
    simp only [T, card_sigma, Finset.sum_mul]
    apply Finset.sum_le_sum; intro a _
    calc
      #(X a) * k ^ Fintype.card J = ∑ _x ∈ X a, k^Fintype.card J := by simp
      _ ≤ _ := Finset.sum_le_sum fun x hx => count_arrays J _ _ _ _ _ (hdens a x hx)
        (hsize a x hx) (hload a x hx)
  obtain ⟨c, hc⟩ := choose_coloring T ok (Fintype.card J * L + 2) (by
    intro ⟨a,x,f⟩ ht
    obtain ⟨hx, hf⟩ := mem_sigma.1 (mem_sigma.1 ht).2
    obtain ⟨hf₁, hf₂⟩ := mem_arrays.1 hf
    exact prescribe_stamps a x _ root active _ (hhead a x hx)
      (fun j => (hex a x hx _ (hf₁ j)).1) (fun j => (hex a x hx _ (hf₁ j)).2)
      hf₂ (fun j => hsize a x hx _ (hf₁ j)))
  let R (a x : V) (f : J → V) := f ∈ F a x ∧ ok ⟨a,x,f⟩ c
  let A (a : V) := Fintype.piFinset (fun _ : J => N a)
  let W (a : V) (f : J → V) := (X a).filter (fun x => R a x f)
  choose d hd0 hd using fun a => exists_max_image univ (W a · |>.card) univ_nonempty
  refine ⟨c, d, fun a => W a (d a), ?_, ?_⟩
  · have hcs : T.filter (fun t => ok t c) = univ.sigma (fun a =>
        (X a).sigma (fun x => (A a).filter (fun f => R a x f))) := by
      ext ⟨a,x,f⟩; simp only [T, R, mem_filter, mem_sigma, mem_univ, true_and]
      constructor
      · rintro ⟨⟨hx,hf⟩, h⟩
        exact ⟨hx, Fintype.mem_piFinset.2 fun i => hN a x hx (mem_arrays.1 hf |>.1 i), hf, h⟩
      · rintro ⟨hx,_,hf,h⟩; exact ⟨⟨hx, hf⟩, h⟩
    have hs (a : V) : ∑ x ∈ X a, #((A a).filter (fun f => R a x f)) ≤
        D ^ Fintype.card J * #(W a (d a)) := by
      have hb : ∑ x ∈ X a, #((A a).filter (fun f => R a x f)) =
          ∑ f ∈ A a, #(W a f) := by
        simp only [W, card_filter]; rw [Finset.sum_comm]
      rw [hb]
      calc
        _ ≤ ∑ _f ∈ A a, #(W a (d a)) := sum_le_sum fun f _ => hd a f (mem_univ _)
        _ = #(N a) ^ Fintype.card J * #(W a (d a)) := by simp [A, Fintype.card_piFinset]
        _ ≤ _ := by gcongr; exact hD a
    calc
      (∑ a, #(X a)) * k^(Fintype.card J) ≤ #T := htemp
      _ ≤ p * #(T.filter fun t => ok t c) := hc
      _ = p * (∑ a, ∑ x ∈ X a, #((A a).filter (fun f => R a x f))) := by simp [hcs]
      _ ≤ p * (∑ a, D ^ Fintype.card J * #(W a (d a))) := Nat.mul_le_mul_left _ <|
        Finset.sum_le_sum fun a _ => hs a
      _ = _ := by rw [← Finset.mul_sum, ← mul_assoc]
  · intro a x hx
    exact mem_filter.1 hx

end Erdos713.Palette
