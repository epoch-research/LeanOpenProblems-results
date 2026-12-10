import Submission.Framework
namespace Apex571
open Finset SimpleGraph
open scoped Classical

namespace PathCount

variable {W : Type} {G : SimpleGraph W} {j k : ℕ}

@[simp] theorem mem_paths [Fintype W] {p : Chain W j} : p ∈ paths G j ↔ IsPath G p := by
  classical simp [paths]

@[simp] theorem mem_goodPaths [Fintype W] {p : Chain W j} {h L} :
    p ∈ goodPaths G j h L ↔ IsPath G p ∧ Good G h L p := by
  classical simp [goodPaths]

/-- Forget the last vertex. The fiber is determined by that vertex. -/
def initChain (p : Chain W (j+1)) : Chain W j := fun i => p i.castSucc

theorem isPath_init {p : Chain W (j+1)} (hp : IsPath G p) : IsPath G (initChain p) :=
  ⟨hp.1.comp (Fin.castSucc_injective _), fun i => hp.2 i.castSucc⟩

theorem eq_of_init_last {p q : Chain W (j+1)} (hi : initChain p = initChain q)
    (he : p (Fin.last (j+1)) = q (Fin.last (j+1))) : p = q := by
  funext i
  exact Fin.lastCases he (fun r => congrFun hi r) i

/-- Add one previously unused neighbor of the last vertex. -/
def snocChain (q : Chain W j) (z : W) : Chain W (j+1) := Fin.snoc q z

theorem isPath_snoc {q : Chain W j} {z : W} (hq : IsPath G q)
    (he : G.Adj (q (Fin.last j)) z) (hz : z ∉ Set.range q) : IsPath G (snocChain q z) := by
  refine ⟨Fin.snoc_injective_of_injective hq.1 hz, ?_⟩
  intro i
  induction i using Fin.lastCases with
  | last =>
    change G.Adj (snocChain q z (Fin.last j).castSucc) (snocChain q z (Fin.last (j+1)))
    simpa only [snocChain, Fin.snoc_castSucc, Fin.snoc_last] using he
  | cast i =>
    change G.Adj (snocChain q z i.castSucc.castSucc) (snocChain q z i.succ.castSucc)
    simpa only [snocChain, Fin.snoc_castSucc] using hq.2 i

/-- Consecutive restriction preserves simplicity and all the edges. -/
theorem isPath_seg {p : Chain W k} (hp : IsPath G p) (o j : ℕ) (ho : o+j ≤ k) :
    IsPath G (seg p o j ho) := by
  constructor
  · intro a b he
    have hv := congrArg Fin.val (hp.1 he)
    change o + a.val = o + b.val at hv
    exact Fin.ext (Nat.add_left_cancel hv)
  · intro i
    exact hp.2 ⟨o + i.val, by omega⟩

end PathCount
open PathCount

theorem paths_from_le {W : Type} [Fintype W] (G : SimpleGraph W) (j D : ℕ)
    (hD : ∀ v, deg G v ≤ D) (x : W) :
    ((paths G j).filter (fun p => p 0 = x)).card ≤ D^j := by
  classical
  induction j with
  | zero =>
    rw [pow_zero, card_le_one]
    intro p hp q hq
    funext i
    have hi : i = 0 := Fin.ext (by omega)
    rw [hi]
    exact (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  | succ j ih =>
    let P (r : ℕ) := (paths G r).filter (fun p => p 0 = x)
    have step : (P (j+1)).card ≤ D * (P j).card := by
      apply card_le_mul_card_image_of_maps_to (f := initChain)
      · intro p hp
        obtain ⟨hp', hx⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_paths.mpr (isPath_init (mem_paths.mp hp')), hx⟩
      · intro q _
        let N := G.neighborFinset (q (Fin.last j))
        calc
          _ ≤ N.card := by
            apply card_le_card_of_injOn (fun p => p (Fin.last (j+1)))
            · intro p hp
              obtain ⟨hp', he⟩ := mem_filter.mp hp
              change p (Fin.last (j+1)) ∈ G.neighborFinset (q (Fin.last j))
              rw [← he]
              exact (G.mem_neighborFinset _ _).mpr ((mem_paths.mp (mem_filter.mp hp').1).2 (Fin.last j))
            · intro p hp q' hq' he
              exact eq_of_init_last ((mem_filter.mp hp).2.trans (mem_filter.mp hq').2.symm) he
          _ ≤ D := by simpa [N, deg] using hD (q (Fin.last j))
    calc
      _ ≤ D * (P j).card := step
      _ ≤ D * D^j := Nat.mul_le_mul_left D ih
      _ = _ := by rw [pow_succ, Nat.mul_comm]

theorem paths_ge {W : Type} [Fintype W] (G : SimpleGraph W) (j d : ℕ)
    (hd : ∀ v, d ≤ deg G v) : Fintype.card W * (d-j)^j ≤ (paths G j).card := by
  classical
  induction j with
  | zero =>
    rw [pow_zero, Nat.mul_one, ← card_univ]
    apply card_le_card_of_injOn (fun x _ => x)
    · intro x _
      exact mem_paths.mpr ⟨fun _ _ _ => Fin.ext (by omega), fun i => Fin.elim0 i⟩
    · intro x _ y _ he
      exact congrFun he 0
  | succ j ih =>
    have step : (d-(j+1)) * (paths G j).card ≤ (paths G (j+1)).card := by
      apply mul_card_image_le_card_of_maps_to (f := initChain)
      · intro p hp
        exact mem_paths.mpr (isPath_init (mem_paths.mp hp))
      · intro q hq
        let U := univ.image q
        let N := G.neighborFinset (q (Fin.last j))
        have hU : U.card ≤ j+1 := by simpa [U] using (card_image_le (s := univ) (f := q))
        have hN : d ≤ N.card := by simpa [N, deg] using hd (q (Fin.last j))
        calc
          d - (j+1) ≤ N.card - U.card := by omega
          _ ≤ (N \ U).card := le_card_sdiff _ _
          _ ≤ _ := by
            apply card_le_card_of_injOn (snocChain q)
            · intro z hz
              obtain ⟨he, hnew⟩ := mem_sdiff.mp hz
              have hz' : z ∉ Set.range q := by
                rintro ⟨i, rfl⟩
                exact hnew (mem_image_of_mem q (mem_univ i))
              refine mem_filter.mpr ⟨mem_paths.mpr (isPath_snoc (mem_paths.mp hq)
                ((G.mem_neighborFinset _ _).mp he) hz'), ?_⟩
              funext i
              simp [initChain, snocChain]
            · intro z _ w _ he
              simpa only [snocChain, Fin.snoc_last] using congrFun he (Fin.last (j+1))
    calc
      _ = (d-(j+1)) * (Fintype.card W * (d-(j+1))^j) := by rw [pow_succ]; ac_rfl
      _ ≤ (d-(j+1)) * (Fintype.card W * (d-j)^j) := by
        gcongr
        omega
      _ ≤ (d-(j+1)) * (paths G j).card := Nat.mul_le_mul_left _ ih
      _ ≤ _ := step

theorem seg_good_mem {W : Type} [Fintype W] {G : SimpleGraph W} {k h : ℕ}
    {L : ℕ → ℕ} {p : Chain W k} (hp : p ∈ goodPaths G k h L)
    (o j : ℕ) (ho : o+j ≤ k) : seg p o j ho ∈ goodPaths G j h L := by
  obtain ⟨hpath, hgood⟩ := mem_goodPaths.mp hp
  refine mem_goodPaths.mpr ⟨isPath_seg hpath o j ho, ?_⟩
  intro u v huv hlen
  let u' : Fin (k+1) := ⟨o+u.val, by omega⟩
  let v' : Fin (k+1) := ⟨o+v.val, by omega⟩
  have hlen' : v'.val - u'.val = v.val - u.val := Nat.add_sub_add_left ..
  have hg := hgood u' v' (by dsimp [u', v']; omega) (hlen' ▸ hlen)
  change ¬ Rich G (v.val-u.val) (L (v.val-u.val)) (p u') (p v')
  simpa only [hlen'] using hg

namespace PathCount

/-- Count over a finite cover; multiplicities from overlapping classes are harmless. -/
theorem weighted_cover {α β : Type} (s : Finset α) (t : Finset β) (u : β → Finset α) (A M : ℕ)
    (hc : ∀ a ∈ s, ∃ b ∈ t, a ∈ u b) (hb : ∀ b ∈ t, A * (u b).card ≤ M) :
    A * s.card ≤ t.card * M := by
  classical
  calc
    A * s.card ≤ A * (t.biUnion u).card :=
      Nat.mul_le_mul_left _ (card_le_card (fun a ha => mem_biUnion.mpr (hc a ha)))
    _ ≤ A * ∑ b ∈ t, (u b).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ b ∈ t, A * (u b).card := mul_sum ..
    _ ≤ ∑ _b ∈ t, M := sum_le_sum hb
    _ = t.card * M := by simp

variable {W : Type} {k j : ℕ}

def leftPart (p : Chain W k) (i : Fin (k+1)) : Chain W i.val := seg p 0 i.val (by omega)
def rightPart (p : Chain W k) (i : Fin (k+1)) : Chain W (k-i.val) :=
  seg p i.val (k-i.val) (by omega)

@[simp] theorem leftPart_zero (p : Chain W k) (i : Fin (k+1)) : leftPart p i 0 = p 0 := rfl
@[simp] theorem leftPart_last (p : Chain W k) (i : Fin (k+1)) :
    leftPart p i (Fin.last i.val) = p i := congrArg p (Fin.ext (Nat.zero_add _))
@[simp] theorem rightPart_zero (p : Chain W k) (i : Fin (k+1)) : rightPart p i 0 = p i := rfl
@[simp] theorem rightPart_last (p : Chain W k) (i : Fin (k+1)) :
    rightPart p i (Fin.last (k-i.val)) = p (Fin.last k) :=
  congrArg p (Fin.ext (Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt)))

/-- Equal segments determine equality at any coordinate in their interval. -/
theorem eqAt_seg {p q : Chain W k} (o j : ℕ) {ho : o+j ≤ k}
    (he : seg p o j ho = seg q o j ho) (i : Fin (k+1)) (hl : o ≤ i.val) (hr : i.val ≤ o+j) :
    p i = q i := by
  let r : Fin (j+1) := ⟨i.val-o, by omega⟩
  let a : Fin (k+1) := ⟨o+r.val, by dsimp [r]; omega⟩
  have ha : a = i := Fin.ext (Nat.add_sub_of_le hl)
  have h : p a = q a := congrFun he r
  rwa [ha] at h

variable [Fintype W]

noncomputable def endFiber (G : SimpleGraph W) (j h : ℕ) (L : ℕ → ℕ) (x y : W) :=
  (goodPaths G j h L).filter (fun p => p 0 = x ∧ p (Fin.last j) = y)

theorem mem_endFiber {G : SimpleGraph W} {p : Chain W j} {h L x y} :
    p ∈ endFiber G j h L x y ↔ p ∈ goodPaths G j h L ∧ p 0 = x ∧ p (Fin.last j) = y :=
  mem_filter

private theorem card_endFiber_one (G : SimpleGraph W) (h : ℕ) (L : ℕ → ℕ) (x y : W) :
    (endFiber G 1 h L x y).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨_, px, py⟩ := mem_endFiber.mp hp
  obtain ⟨_, qx, qy⟩ := mem_endFiber.mp hq
  funext i
  by_cases hi : i.val = 0
  · have e : i = 0 := Fin.ext hi
    rw [e]; exact px.trans qx.symm
  · have e : i = Fin.last 1 := by
      apply Fin.ext
      change i.val = 1
      have := i.isLt
      omega
    rw [e]; exact py.trans qy.symm

/-- Prescribing an internal hit splits the fixed-end fiber into two smaller fixed-end fibers. -/
private theorem card_with_hit (G : SimpleGraph W) (h : ℕ) (L : ℕ → ℕ) (x y : W)
    (i : Fin (j+1)) (z : W) :
    ((endFiber G j h L x y).filter (fun p => p i = z)).card ≤
      (endFiber G i.val h L x z).card * (endFiber G (j-i.val) h L z y).card := by
  classical
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => (leftPart p i, rightPart p i))
  · intro p hp
    obtain ⟨hp', hz⟩ := mem_filter.mp hp
    obtain ⟨hg, hx, hy⟩ := mem_endFiber.mp hp'
    exact mem_product.mpr
      ⟨mem_endFiber.mpr ⟨seg_good_mem hg 0 i.val (by omega), (leftPart_zero p i).trans hx,
          (leftPart_last p i).trans hz⟩,
       mem_endFiber.mpr ⟨seg_good_mem hg i.val (j-i.val) (by omega), (rightPart_zero p i).trans hz,
          (rightPart_last p i).trans hy⟩⟩
  · intro p _ q _ he
    funext r
    by_cases hr : r.val ≤ i.val
    · exact eqAt_seg 0 i.val (ho := by omega) (congrArg Prod.fst he) r (by omega) (by omega)
    · exact eqAt_seg i.val (j-i.val) (ho := by omega) (congrArg Prod.snd he) r (by omega) (by omega)

private theorem goodFiber_step (G : SimpleGraph W) (h : ℕ) (L : ℕ → ℕ) (x y : W)
    (hj : 2 ≤ j) (hjh : j ≤ h) {F : ℕ}
    (hF : ∀ i, 1 ≤ i → i < j → ∀ a b, (endFiber G i h L a b).card ≤ F) :
    (endFiber G j h L x y).card ≤ ((j+1) * L j) * (F * F) := by
  classical
  let P := endFiber G j h L x y
  by_cases hne : P.Nonempty
  · obtain ⟨p, hp⟩ := hne
    obtain ⟨hpg, hpx, hpy⟩ := mem_endFiber.mp hp
    have hn : ¬ Rich G j (L j) x y := by
      have hn' := (mem_goodPaths.mp hpg).2 0 (Fin.last j) (by simpa using hj) (by simpa using hjh)
      simpa [hpx, hpy] using hn'
    unfold Rich at hn
    push Not at hn
    obtain ⟨S, hS, hit⟩ := hn
    let I := univ.filter (fun i : Fin (j+1) => 0 < i.val ∧ i.val < j)
    let T := I ×ˢ S
    let U (iz : Fin (j+1) × W) := P.filter (fun q => q iz.1 = iz.2)
    have hcov : ∀ q ∈ P, ∃ iz ∈ T, q ∈ U iz := by
      intro q hq
      obtain ⟨hg, hx, hy⟩ := mem_endFiber.mp hq
      obtain ⟨i, hi, hij, his⟩ := hit q (mem_goodPaths.mp hg).1 hx hy
      exact ⟨(i, q i), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hi, hij⟩, his⟩,
        mem_filter.mpr ⟨hq, rfl⟩⟩
    have hcard : ∀ iz ∈ T, 1 * (U iz).card ≤ F * F := by
      rintro ⟨i,z⟩ hiz
      obtain ⟨hi, hij⟩ := (mem_filter.mp (mem_product.mp hiz).1).2
      change 0 < i.val at hi
      change i.val < j at hij
      rw [one_mul]
      exact (card_with_hit G h L x y i z).trans
        (Nat.mul_le_mul (hF i.val hi hij x z) (hF (j-i.val) (by omega) (by omega) z y))
    have hI : I.card ≤ j+1 := (card_filter_le _ _).trans_eq (card_fin _)
    have hT : T.card ≤ (j+1) * L j := by
      rw [show T.card = I.card * S.card from card_product ..]
      exact Nat.mul_le_mul hI hS
    calc
      P.card ≤ T.card * (F * F) := by simpa only [one_mul] using weighted_cover P T U 1 _ hcov hcard
      _ ≤ _ := Nat.mul_le_mul_right _ hT
  · change P.card ≤ _
    simp [not_nonempty_iff_eq_empty.mp hne]

/-- Induct on the maximum length, retaining a common bound for all shorter pieces. -/
private theorem goodFiber_aux (h : ℕ) (L : ℕ → ℕ) (n : ℕ) : ∃ F : ℕ, 1 ≤ F ∧
    ∀ (W : Type) [Fintype W] (G : SimpleGraph W) (j : ℕ), 1 ≤ j → j ≤ n → j ≤ h → ∀ x y,
      (endFiber G j h L x y).card ≤ F := by
  induction n with
  | zero =>
    refine ⟨1, by decide, ?_⟩
    intro W _ G j hj hjn; omega
  | succ n ih =>
    obtain ⟨F, hF, H⟩ := ih
    let M := ((n+2) * L (n+1)) * (F * F)
    refine ⟨F + M, by omega, ?_⟩
    intro W _ G j hj hjn hjh x y
    by_cases hjold : j ≤ n
    · exact (H W G j hj hjold hjh x y).trans (by omega)
    have hjs : j = n+1 := by omega
    by_cases hjone : j = 1
    · rw [hjone]
      exact (card_endFiber_one G h L x y).trans (by omega)
    calc
      (endFiber G j h L x y).card ≤ ((j+1) * L j) * (F * F) :=
        goodFiber_step G h L x y (by omega) hjh (fun i hi hij => H W G i hi (by omega) (by omega))
      _ ≤ F + M := by subst j; exact Nat.le_add_left ..

end PathCount

theorem goodFiber_bound (h : ℕ) (L : ℕ → ℕ) : ∃ F : ℕ, 1 ≤ F ∧
    ∀ (W : Type) [Fintype W] (G : SimpleGraph W) (j : ℕ), 1 ≤ j → j ≤ h → ∀ x y : W,
    ((goodPaths G j h L).filter (fun p => p 0 = x ∧ p (Fin.last j) = y)).card ≤ F := by
  obtain ⟨F, hF, H⟩ := goodFiber_aux h L h
  exact ⟨F, hF, fun W _ G j hj hjh => H W G j hj hjh hjh⟩

namespace PathCount

variable {W : Type} {G : SimpleGraph W} {k j : ℕ}

def revChain (p : Chain W k) : Chain W k := fun i => p i.rev

theorem revChain_injective : Function.Injective (@revChain W k) := by
  intro p q he
  funext i
  simpa only [revChain, Fin.rev_rev] using congrFun he i.rev

theorem isPath_rev {p : Chain W k} (hp : IsPath G p) : IsPath G (revChain p) := by
  refine ⟨hp.1.comp Fin.rev_injective, ?_⟩
  intro i
  simpa only [revChain, Fin.rev_castSucc, Fin.rev_succ] using (hp.2 i.rev).symm

def middlePart (p : Chain W k) (u v : Fin (k+1)) : Chain W (v.val-u.val) :=
  seg p u.val (v.val-u.val) (by omega)

@[simp] theorem middlePart_zero (p : Chain W k) (u v : Fin (k+1)) :
    middlePart p u v 0 = p u := rfl

theorem middlePart_last (p : Chain W k) (u v : Fin (k+1)) (huv : u.val ≤ v.val) :
    middlePart p u v (Fin.last (v.val-u.val)) = p v :=
  congrArg p (Fin.ext (Nat.add_sub_of_le huv))

variable [Fintype W]

/-- Fix an ordered segment and its position. Send each extension to the reversed prefix
and the forward suffix, starting at the two prescribed ends of the segment. -/
theorem extensions_bound (G : SimpleGraph W) (D : ℕ) (hD : ∀ v, deg G v ≤ D)
    (s : Finset (Chain W k)) (hs : s ⊆ paths G k) (u v : Fin (k+1)) (huv : u.val ≤ v.val)
    (q : Chain W (v.val-u.val)) :
    (s.filter (fun p => middlePart p u v = q)).card ≤ D^(k-(v.val-u.val)) := by
  classical
  let X := (paths G u.val).filter (fun a => a 0 = q 0)
  let Y := (paths G (k-v.val)).filter (fun b => b 0 = q (Fin.last (v.val-u.val)))
  calc
    _ ≤ (X ×ˢ Y).card := by
      apply card_le_card_of_injOn (fun p => (revChain (leftPart p u), rightPart p v))
      · intro p hp
        obtain ⟨hps, he⟩ := mem_filter.mp hp
        have hpath := mem_paths.mp (hs hps)
        have hx : p u = q 0 := (middlePart_zero p u v).symm.trans (congrFun he 0)
        have hy : p v = q (Fin.last (v.val-u.val)) :=
          (middlePart_last p u v huv).symm.trans (congrFun he _)
        exact mem_product.mpr
          ⟨mem_filter.mpr ⟨mem_paths.mpr (isPath_rev (isPath_seg hpath 0 u.val (by omega))),
              by simpa only [revChain, Fin.rev_zero, leftPart_last] using hx⟩,
           mem_filter.mpr ⟨mem_paths.mpr (isPath_seg hpath v.val (k-v.val) (by omega)),
              (rightPart_zero p v).trans hy⟩⟩
      · intro p hp p' hp' he
        have hleft : leftPart p u = leftPart p' u := revChain_injective (congrArg Prod.fst he)
        have hmid : middlePart p u v = middlePart p' u v :=
          (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
        funext i
        by_cases hi : i.val ≤ u.val
        · exact eqAt_seg 0 u.val (ho := by omega) hleft i (by omega) (by omega)
        by_cases hi' : i.val ≤ v.val
        · exact eqAt_seg u.val (v.val-u.val) (ho := by omega) hmid i (by omega) (by omega)
        · exact eqAt_seg v.val (k-v.val) (ho := by omega) (congrArg Prod.snd he) i (by omega) (by omega)
    _ = X.card * Y.card := card_product ..
    _ ≤ D^u.val * D^(k-v.val) := Nat.mul_le_mul (paths_from_le G _ D hD _) (paths_from_le G _ D hD _)
    _ = D^(k-(v.val-u.val)) := by rw [← pow_add]; congr 1; omega

private theorem rich_subsegment_le (G : SimpleGraph W) (D : ℕ) (hD : ∀ v, deg G v ≤ D)
    (u v : Fin (k+1)) (huv : u.val ≤ v.val) (N : ℕ) :
    ((paths G k).filter (fun p => Rich G (v.val-u.val) N (p u) (p v))).card ≤
      D^(k-(v.val-u.val)) * (richPaths G (v.val-u.val) N).card := by
  classical
  apply card_le_mul_card_image_of_maps_to (f := fun p => middlePart p u v)
  · intro p hp
    obtain ⟨hpp, hpr⟩ := mem_filter.mp hp
    apply mem_filter.mpr
    exact ⟨mem_paths.mpr (isPath_seg (mem_paths.mp hpp) u.val (v.val-u.val) (by omega)),
      by simpa only [middlePart_zero, middlePart_last _ _ _ huv] using hpr⟩
  · intro q _
    exact extensions_bound G D hD _ (filter_subset _ _) u v huv q

end PathCount

theorem nbad_bound {W : Type} [Fintype W] (G : SimpleGraph W) (k h D A : ℕ)
    (L : ℕ → ℕ) (hD : ∀ v, deg G v ≤ D)
    (hb : ∀ j, 2 ≤ j → j ≤ h → A * (richPaths G j (L j)).card ≤ Fintype.card W * D^j) :
    A * ((paths G k) \ (goodPaths G k h L)).card ≤ (k+1)^2 * Fintype.card W * D^k := by
  classical
  let I := univ.filter (fun uv : Fin (k+1) × Fin (k+1) =>
    uv.1.val + 2 ≤ uv.2.val ∧ uv.2.val - uv.1.val ≤ h)
  let C (uv : Fin (k+1) × Fin (k+1)) := (paths G k).filter (fun p =>
    Rich G (uv.2.val-uv.1.val) (L (uv.2.val-uv.1.val)) (p uv.1) (p uv.2))
  have hc : ∀ p ∈ (paths G k) \ (goodPaths G k h L), ∃ uv ∈ I, p ∈ C uv := by
    intro p hp
    obtain ⟨hpp, hng⟩ := mem_sdiff.mp hp
    have hn : ¬ Good G h L p := fun hg => hng (mem_goodPaths.mpr ⟨mem_paths.mp hpp, hg⟩)
    unfold Good at hn
    push Not at hn
    obtain ⟨u, v, huv, hvh, hr⟩ := hn
    exact ⟨(u,v), mem_filter.mpr ⟨mem_univ _, huv, hvh⟩, mem_filter.mpr ⟨hpp, hr⟩⟩
  have hb' : ∀ uv ∈ I, A * (C uv).card ≤ Fintype.card W * D^k := by
    rintro ⟨u,v⟩ huv
    obtain ⟨hlo, hhi⟩ := (mem_filter.mp huv).2
    change u.val + 2 ≤ v.val at hlo
    let j := v.val - u.val
    change j ≤ h at hhi
    have hj : 2 ≤ j := by dsimp [j]; omega
    have hjk : j ≤ k := by dsimp [j]; omega
    calc
      A * (C (u,v)).card ≤ A * (D^(k-j) * (richPaths G j (L j)).card) :=
        Nat.mul_le_mul_left _ (rich_subsegment_le G D hD u v (by omega) (L j))
      _ = (A * (richPaths G j (L j)).card) * D^(k-j) := by ac_rfl
      _ ≤ (Fintype.card W * D^j) * D^(k-j) := Nat.mul_le_mul_right _ (hb j hj hhi)
      _ = Fintype.card W * D^k := by rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hjk]
  have hI : I.card ≤ (k+1)^2 := by simpa [pow_two] using card_le_univ I
  calc
    _ ≤ I.card * (Fintype.card W * D^k) := weighted_cover _ I C A _ hc hb'
    _ ≤ (k+1)^2 * (Fintype.card W * D^k) := Nat.mul_le_mul_right _ hI
    _ = _ := (Nat.mul_assoc ..).symm
end Apex571
