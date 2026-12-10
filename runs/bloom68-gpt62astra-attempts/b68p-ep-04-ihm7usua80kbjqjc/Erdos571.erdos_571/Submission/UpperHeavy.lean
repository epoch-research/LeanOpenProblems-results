import Submission.UpperRoute
import Submission.PathPack
import Submission.PathTuple

/-! Many heavy paths of any length up to the requested length force a model. -/
namespace E571.Heavy
open Finset StringPath

open scoped Classical in
noncomputable def heavy {V : Type} {j : ℕ} (Q : Finset (StringPath V j)) (F : ℕ) :=
  Q.filter (fun p => F < (between Q (ends p)).card)

set_option maxHeartbeats 900000 in
open scoped Classical in
/-- Both thresholds are chosen before the host. Only the bound `g` on *shorter*
pieces is used in finding a common tuple and controlling the forbidden vertices. -/
theorem heavy_forces (S : Shape) (l j K T g : ℕ) (hj : 2 ≤ j) (hjk : j ≤ l+1)
    (hK : 0 < K) (hT : 0 < T) (hg : 0 < g) : ∃ F d₀ : ℕ, 0 < F ∧
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ), 0 < Fintype.card V → d₀ ≤ d →
    (∀ v, G.degree v ≤ K*d) → ∀ Q : Finset (StringPath V j),
    (∀ p ∈ Q, Edges G p ∧ Function.Injective p) → Packed Q (j-1) g →
    Fintype.card V * d^j ≤ T * (heavy Q F).card → Model S l G := by
  let B := routeBudget S l
  obtain ⟨A,d₁,hA,tuple⟩ := PathSelect.common_tuple K (j-1) (B+1) (T*g) hK (by positivity)
  let F := (j+1)*B*(g*g) + A*(j*B*K^(j-1)) + 1
  refine ⟨F,max d₁ (A*(B+1)+1), by dsimp [F]; omega, ?_⟩
  intro V _ G d hn hd hdeg Q hQ hpack hdense
  have hdpos : 0 < d := by omega
  let D := K*d
  have hD : 0 < D := Nat.mul_pos hK hdpos
  have hi : 1+(j-1) = j := by omega
  let second (p : StringPath V j) := p ⟨1,by omega⟩
  have un : (univ : Finset V).Nonempty := card_pos.1 (by simpa using hn)
  obtain ⟨v,-,hv⟩ := PathSelect.pin (heavy Q F) univ second (fun _ _ => mem_univ _) un
  let P := (heavy Q F).filter (fun p => second p = v)
  have hsize : d^j ≤ T * P.card := Nat.le_of_mul_le_mul_left (calc
    Fintype.card V * d^j ≤ _ := hdense
    _ ≤ T * (univ.card * P.card) := Nat.mul_le_mul_left _ hv
    _ = Fintype.card V * (T*P.card) := by rw [card_univ]; ring) hn
  let tail (p : StringPath V j) := piece p 1 (j-1) hi.le
  have tailEnd (p : StringPath V j) : last (tail p) = last p := congrArg p (Fin.ext hi)
  have hh (p) (hp : p ∈ P) : p ∈ Q ∧ F < (between Q (ends p)).card ∧ second p = v := by
    obtain ⟨hp,hv⟩ := mem_filter.1 hp; exact ⟨(mem_filter.1 hp).1,(mem_filter.1 hp).2,hv⟩
  let X := G.neighborFinset v
  let Y := P.image last
  have hX : X.card ≤ K*d := hdeg v
  have hY : Y.card ≤ D^(j-1) := by
    let tails := P.image tail
    have ht p (hp : p ∈ tails) : Edges G p ∧ first p = v := by
      obtain ⟨q,hq,rfl⟩ := mem_image.1 hp; exact ⟨edges_piece (hQ _ (hh _ hq).1).1 _ _ _,(hh _ hq).2.2⟩
    have hcard := count_piece tails (fun p h => (ht p h).1) hD hdeg 0 0 (by omega) (fun _ => v) (by
      intro p h; funext i; have hi : i = 0 := Fin.ext (by omega)
      subst i; exact (ht p h).2)
    have hs : Y ⊆ tails.image last := by
      intro y h; obtain ⟨p,hp,rfl⟩ := mem_image.1 h; exact mem_image.2 ⟨tail p,mem_image_of_mem _ hp,tailEnd p⟩
    exact (card_le_card hs).trans (card_image_le.trans (by simpa using hcard))
  let R (x y : V) := F < (between Q (x,y)).card
  let pairs := (X ×ˢ Y).filter (fun p => R p.1 p.2)
  have hpair : P.card ≤ g*pairs.card := by
    apply card_le_mul_card_image_of_maps_to (f := ends)
    · intro p hp; obtain ⟨hm,hr,hs⟩ := hh p hp
      have hh : G.Adj (second p) (first p) := ((hQ _ hm).1 (⟨0,by omega⟩ : Fin j)).symm
      rw [hs] at hh
      exact mem_filter.2 ⟨mem_product.2 ⟨(G.mem_neighborFinset _ _).2 hh,mem_image_of_mem last hp⟩,hr⟩
    · intro b _; apply le_trans _ (hpack 1 (j-1) hi.le le_rfl (v,b.2))
      apply card_le_card_of_injOn tail
      · intro p h; obtain ⟨hp,eq⟩ := mem_filter.1 h
        exact mem_filter.2 ⟨mem_image_of_mem _ (hh p hp).1, Prod.ext (hh p hp).2.2 ((tailEnd p).trans (congrArg Prod.snd eq))⟩
      · intro p hp q hq e; funext i; by_cases h : i.val = 0
        · rw [show i = 0 from Fin.ext h]; exact congrArg Prod.fst ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm)
        let r : Fin (j-1+1) := ⟨i.val-1,by omega⟩
        have eq : (⟨1+r.val,by dsimp [r]; omega⟩ : Fin (j+1)) = i := Fin.ext (by dsimp [r]; omega)
        simpa only [tail,piece,eq] using congrFun e r
  have hd' : d^(j-1+1) ≤ T*g*pairs.card := by
    rw [show j-1+1 = j by omega,Nat.mul_assoc]; exact hsize.trans (Nat.mul_le_mul_left _ hpair)
  obtain ⟨U,hUX,hU,W,-,hW,hR⟩ := tuple d (by omega) hdpos X Y R hX hY (by convert hd' using 3; ext p; simp [pairs])
  have hwbig : B < W.card := by
    have hdle : d ≤ d^(j-1) := Nat.le_self_pow (by omega) d
    by_contra! hh; have := Nat.mul_le_mul_left A hh; have := Nat.mul_le_mul_left A (by omega : B ≤ B+1); omega
  obtain ⟨xstar,hstar⟩ := card_pos.1 (by omega : 0 < U.card)
  let paths := Q.filter (fun p => first p = xstar ∧ last p ∈ W)
  have hpaths : (F+1)*W.card ≤ paths.card := by
    rw [card_eq_sum_card_fiberwise (s := paths) (t := W) (f := last) (fun p h => (mem_filter.1 h).2.2)]
    rw [Nat.mul_comm]; simpa using sum_le_sum (s := W) (f := fun _ => F+1) (g := fun y => (paths.filter (fun p => last p = y)).card) (by
      intro y hy; refine (hR xstar hstar y hy).trans_le ?_
      apply card_le_card; intro p hp; obtain ⟨hp,he⟩ := mem_filter.1 hp
      have he' : last p = y := congrArg Prod.snd he
      exact mem_filter.2 ⟨mem_filter.2 ⟨hp,congrArg Prod.fst he,he' ▸ hy⟩,he'⟩)
  have hforce : j*B*D^(j-1) < paths.card := calc
    _ = (j*B*K^(j-1)) * d^(j-1) := by dsimp [D]; rw [mul_pow]; ring
    _ ≤ (j*B*K^(j-1)) * (A*W.card) := Nat.mul_le_mul_left _ hW
    _ < (F+1)*W.card := by rw [←Nat.mul_assoc]; apply Nat.mul_lt_mul_of_pos_right _ (by omega); dsimp [F]; rw [Nat.mul_comm _ A]; omega
    _ ≤ _ := hpaths
  have hgen : xstar ∈ layers G W B j := by
    by_contra hn
    have hbad := count_outside_layer W B D hD hdeg j xstar hn paths (fun p h => ⟨(hQ p (mem_filter.1 h).1).1,(mem_filter.1 h).2⟩)
    have hgt := Nat.mul_lt_mul_of_pos_right hforce hD
    rw [Nat.mul_assoc,←pow_succ,show j-1+1 = j by omega] at hgt
    omega
  apply model_of_rich_layers S l j hj hjk U W v xstar (by omega) hwbig (fun x h => (G.mem_neighborFinset _ _).1 (hUX h)) hstar hgen
  intro x hx y hy Z hz
  apply link_of_rich Q g hpack hQ x y Z
  exact ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (j+1) hz)).trans (by dsimp [F,B]; omega : (j+1)*routeBudget S l*(g*g) ≤ F)).trans_lt (hR _ hx _ hy)

end E571.Heavy
