import Submission.HeavyCore
import Submission.HeavyPrefix
import Submission.DenseRows
import Submission.HeavySuffix
import Submission.HeavyAssemble
import Submission.HeavyPort
import Submission.HeavyEntrance
import Submission.LightStages

/-! # The heavy-path embedding lemma

A sufficiently frequent family of heavy paths forces the anchored complete subdivision.
Pin the second vertex, pass to a high minimum degree core of the last edges between
penults and terminals, and grow a star with private tails ending in terminals of that core.
The positive proportion of rich partners for *each* terminal allows choosing the row centers
together in the neighborhood of the pinned vertex. All paths from those centers to the
designated terminals can finally be attached while avoiding the existing vertices.
-/
namespace Erdos571.Heavy
open Finset Fintype Function SimpleGraph
open scoped Classical

private theorem grid_of_large_core (j h s c : ℕ) (hj : 1 ≤ j) (hc : 1 ≤ c) :
    ∃ M N Q : ℕ, 1 ≤ M ∧ ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (w : V) (X Z Y : Finset V)
      (R : V → V → Prop) [DecidableRel R],
      N ≤ X.card → (∀ x ∈ X, G.Adj w x) → Z.Nonempty → Y.Nonempty →
      (∀ z ∈ Z, M ≤ (Y.filter (G.Adj z)).card) →
      (∀ y ∈ Y, M ≤ (Z.filter (G.Adj y)).card) →
      (∀ y ∈ Y, X.card ≤ c * (X.filter (fun x => R x y)).card) →
      (∀ x ∈ X, ∀ y ∈ Y, R x y → Rich G j Q x y) →
      Nonempty (AnchoredGrid G (j+h) s) := by
  let m := denseRowsCount c s
  let a := card (Pref h m s)
  let M := a + 2
  let N := 2 * c * ((a + 1) + s + 1)
  let Q := (a + 1) + s + s * s * (j+1)
  refine ⟨M, N, Q, by dsimp [M]; omega, ?_⟩
  intro V _ _ G _ w X Z Y R _ hN hX hnZ hnY hZY hYZ hd hrich
  obtain ⟨p, hpw, hpstar, hpstep, hlast⟩ := exists_prefix G Z Y hnZ hnY w
    (h := h) (m := m) (s := s) (M := M) le_rfl hZY hYZ
  let W := insert w (univ.map p)
  have hW : W.card ≤ a + 1 := by
    simpa only [card_map, card_univ] using Finset.card_insert_le w (univ.map p)
  let z (i : Fin s) (b : Fin m) := preSeq p i b (Fin.last h)
  have hfreq (i : Fin s) (b : Fin m) : X.card ≤ c * (X.filter (fun x => R x (z i b))).card :=
    hd _ (hlast i b)
  obtain ⟨xs, cols, hxs, hxsW, hall⟩ := exists_dense_rows hc X W (fun i b x => R x (z i b))
    ((Nat.mul_le_mul_left _ (by omega : W.card + s + 1 ≤ (a+1)+s+1)).trans hN) hfreq
  let WB := W ∪ univ.map xs
  have hWB : WB.card ≤ (a+1)+s := by
    simpa only [WB, card_map, card_univ, Fintype.card_fin] using (Finset.card_union_le W (univ.map xs)).trans
      (Nat.add_le_add_right hW _)
  let src (e : Fin s × Fin s) := xs e.1
  let dst (e : Fin s × Fin s) := z e.1 (cols e.2)
  have hrich' (e : Fin s × Fin s) : Rich G j Q (src e) (dst e) :=
    hrich _ (hxs _) _ (hlast _ _) (hall _ _)
  have hQ : WB.card + card (Fin s × Fin s) * (j+1) ≤ Q := by
    simpa only [Q, card_prod, Fintype.card_fin] using (Nat.add_le_add_right hWB (s * s * (j+1)))
  obtain ⟨rr, hdis, hsep⟩ := exists_private_routes WB G j Q src dst hrich' hQ
  have hmW (i) : p i ∈ W := mem_insert_of_mem (Finset.mem_map_of_mem p (mem_univ i))
  have hwW : w ∈ W := mem_insert_self ..
  have havoid (e : Fin s × Fin s) (v : V) (hv : v ∈ WB) : v ∉ (rr e).inside :=
    fun hmem => Finset.disjoint_left.mp (hdis e) hmem hv
  exact grid_of_routes hj p w hpw hpstar hpstep xs cols
    (fun i heq => hxsW i (heq ▸ hwW))
    (fun i a heq => hxsW i (heq ▸ hmW a))
    (fun i => hX _ (hxs i)) rr
    (fun e => havoid e w (mem_union_left _ hwW))
    (fun e a => havoid e (p a) (mem_union_left _ (hmW a)))
    (fun e i => havoid e (xs i) (mem_union_right _ (mem_map_of_mem xs (mem_univ i)))) hsep

private theorem rich_of_avoids {V : Type*} {G : SimpleGraph V} {j M Q : ℕ} {u v : V}
    (hM : M ≤ Q) (hr : Routes.Avoids (j := j) G Q u v) : Rich G j M u v := by
  intro S hS
  obtain ⟨p, hp, h0, h1, hav⟩ := hr S (hS.trans hM)
  let r : Route G j u v := ⟨p, h0, h1, hp.2, hp.1⟩
  refine ⟨r, Finset.disjoint_left.mpr ?_⟩
  intro y hy
  obtain ⟨i,hi,rfl⟩ := (mem_image.mp hy)
  obtain ⟨hne₀, hnel⟩ := (mem_filter.mp hi).2
  apply hav
  · have h0 : i.val ≠ 0 := fun h => hne₀ (Fin.ext h)
    omega
  · have hl : i.val ≠ j := fun h => hnel (Fin.ext h)
    omega

/-- If an anchored model of the full subdivision template guarantees a copy of `H`,
then the frequent-heavy-path alternative is impossible in `H`-free hosts. -/
theorem heavySparse_of_port {A : Type*} (H : SimpleGraph A) (s l : ℕ)
    (hm : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      PortModel G (fun _ _ : Fin s => True) l → H ⊑ G) : Routes.HeavySparse H (l+1) := by
  intro j hj hjk C B
  let L := C*B+1
  let h := l+1-j
  have heq : j+h = l+1 := by dsimp [h]; omega
  obtain ⟨M,N,Q,hM,hgrid⟩ := grid_of_large_core j h s (2*L) (by omega) (by dsimp [L]; omega)
  let K := max Q (coreQ L M)
  refine ⟨K, (N+1)*L + 1, ?_⟩
  intro n G Δ P hΔ hn hdeg hfree hv htrip hAlt
  by_contra! hlarge
  let R := Routes.Avoids (j := j) G K
  obtain ⟨w, X, Y, hXadj, hX, hY, hD⟩ := Routes.pin_heavy G (C := C) (B := B) hj hdeg P R hv (fun x w y => by
    convert! htrip x w y using 1
    congr 1
    ext q
    simp only [mem_filter]) hAlt
    (by simpa only [Fintype.card_fin] using hlarge)
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hD' : Δ^j ≤ ((X ×ˢ Y).filter (fun xy => R xy.1 xy.2)).card * L := hD.le.trans
    (Nat.mul_le_mul_left _ (by dsimp [L]; omega))
  have hcore (x) (_ : x ∈ X) (y) (_ : y ∈ Y) (hxy : R x y) : Rich G j (coreQ L M) x y :=
    rich_of_avoids (Nat.le_max_right ..) hxy
  obtain ⟨Z,Y',hsub,hZ,hYn,hZY,hYZ,hfreq⟩ := exists_heavy_core G hj (by omega) hM hL hdeg X Y
    hX hY R hD' hcore
  have hp : Δ^j ≤ X.card * Δ^(j-1) * L := hD'.trans (by
    gcongr
    exact (card_filter_le ..).trans ((Finset.card_product ..).le.trans (Nat.mul_le_mul_left _ hY)))
  have he : Δ^j = Δ * Δ^(j-1) := by rw [← pow_succ', show j - 1 + 1 = j by omega]
  rw [he, Nat.mul_right_comm] at hp
  have hxlt : Δ ≤ X.card * L := Nat.le_of_mul_le_mul_right hp (pow_pos (by omega) _)
  have hNX : N ≤ X.card := by
    by_contra! hbad
    have ht : X.card * L ≤ (N+1)*L := Nat.mul_le_mul_right L (hbad.le.trans (Nat.le_succ N))
    omega
  obtain ⟨grid⟩ := hgrid G w X Z Y' R hNX hXadj hZ hYn hZY hYZ hfreq
    (fun _ _ _ _ hxy => rich_of_avoids (Nat.le_max_left ..) hxy)
  have grid' : AnchoredGrid G (l+1) s := heq ▸ grid
  exact hfree (hm n G grid'.toPort)

end Erdos571.Heavy
