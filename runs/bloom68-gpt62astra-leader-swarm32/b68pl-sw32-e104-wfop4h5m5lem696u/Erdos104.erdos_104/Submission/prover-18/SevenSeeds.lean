import FormalConjecturesUtil

/-! # Common opposite seed rosters in a family of actual marks

Two fixed ordered lists of distinct opposite sites retain a polynomial fraction of the
original marks. Every selected site's roster is witnessed by *different original marks*,
not just by pairs in a completed bipartite graph.
-/

namespace Erdos104.SevenSeeds
open Finset Fintype

variable {E B C : Type*} [Fintype E]

noncomputable def star (b : E → B) (x : B) : Finset E := by
  classical exact univ.filter (fun e ↦ b e = x)

noncomputable def pairFiber (b : E → B) (c : E → C) (x : B) (y : C) : Finset E := by
  classical exact univ.filter (fun e ↦ b e = x ∧ c e = y)

noncomputable def nbr (b : E → B) (c : E → C) (x : B) : Finset C := by
  classical exact (star b x).image c

@[simp] theorem mem_nbr (b : E → B) (c : E → C) (x : B) (y : C) :
    y ∈ nbr b c x ↔ ∃ e, b e = x ∧ c e = y := by classical simp [nbr, star]

private theorem star_bound (b : E → B) (c : E → C) (μ : ℕ)
    (h : ∀ x y, (pairFiber b c x y).card ≤ μ) (x : B) :
    (star b x).card ≤ μ * (nbr b c x).card := by
  classical
  apply card_le_mul_card_image
  intro y _
  simpa [pairFiber,star,filter_filter] using h x y

private noncomputable def weak (b : E → B) (c : E → C) (t : ℕ) : Finset E := by
  classical exact univ.filter (fun e ↦ (nbr b c (b e)).card < t)

private theorem weak_bound [Fintype B] (b : E → B) (c : E → C) (μ t : ℕ)
    (h : ∀ x y, (pairFiber b c x y).card ≤ μ) :
    (weak b c t).card ≤ μ*t*Fintype.card B := by
  classical
  apply card_le_mul_card_image_of_maps_to (t := (univ : Finset B)) (f := b)
      (fun _ _ ↦ mem_univ _) (μ*t)
  intro x _
  by_cases hx : (nbr b c x).card < t
  · refine (card_le_card (t := star b x) ?_).trans ((star_bound b c μ h x).trans ?_)
    · intro e he; simpa [star] using (mem_filter.mp he).2
    · exact Nat.mul_le_mul_left _ hx.le
  · simp only [weak,filter_filter]
    rw [filter_false_of_mem]
    · simp
    · rintro e _ ⟨he,hb⟩; exact hx (hb ▸ he)

private noncomputable def rosterMap {X : Type*} (S : Finset X) (r : ℕ) :
    (Fin r ↪ S) ↪ (Fin r ↪ X) :=
  ⟨fun u ↦ u.trans (Function.Embedding.subtype _), fun u v h ↦ by
    ext i; exact congrFun (congrArg DFunLike.coe h) i⟩

private noncomputable def rosters {X : Type*} (S : Finset X) (r : ℕ) : Finset (Fin r ↪ X) := by
  classical exact univ.map (rosterMap S r)

private theorem roster_card {X : Type*} (S : Finset X) (r : ℕ) :
    (rosters S r).card = S.card.descFactorial r := by
  classical
  simp [rosters,Fintype.card_embedding_eq]

private theorem mem_roster {X : Type*} (S : Finset X) (r : ℕ) (u : Fin r ↪ X)
    (hu : u ∈ rosters S r) (i : Fin r) : u i ∈ S := by
  classical
  obtain ⟨f,_,rfl⟩ := mem_map.mp hu
  exact (f i).2

/-- For the site `x`, an actual distinct mark through each opposite seed. -/
def Captured {r : ℕ} (b : E → B) (c : E → C) (x : B) (s : Fin r ↪ C) : Prop :=
  ∃ w : Fin r ↪ E, ∀ i, b (w i) = x ∧ c (w i) = s i

private theorem captured_of_roster {r : ℕ} (b : E → B) (c : E → C) (x : B) (s : Fin r ↪ C)
    (hs : s ∈ rosters (nbr b c x) r) : Captured b c x s := by
  classical
  choose w hw using fun i ↦ (mem_nbr b c x (s i)).mp (mem_roster _ _ _ hs i)
  refine ⟨⟨w,fun i j h ↦ s.injective ?_⟩,hw⟩
  exact (hw i).2.symm.trans ((congrArg c h).trans (hw j).2)

/-- Finite exact simultaneous dependent sampling. Here `m=|E|`, `n` bounds both site
population sizes, there are at most `μ` marks per role pair, and `d+r ≤ m/(4μn)`.
One pair of `r`-seed rosters retains at least `m/2 * (d/n)^(2r)` actual marks. -/
theorem select [Fintype B] [Fintype C] (b : E → B) (c : E → C) (μ n d r : ℕ)
    (hb : Fintype.card B ≤ n) (hc : Fintype.card C ≤ n)
    (hcap : ∀ x y, (pairFiber b c x y).card ≤ μ) (hd : 0 < d) (hm : 0 < Fintype.card E)
    (ht : 4*(μ*(d+r)*n) ≤ Fintype.card E) :
    ∃ (s : Fin r ↪ B) (t : Fin r ↪ C) (H : Finset E),
      Fintype.card E * d^(r+r) ≤ 2*(n^(r+r)*H.card) ∧
      ∀ e ∈ H, Captured b c (b e) t ∧ Captured c b (c e) s := by
  classical
  have hcap' (y x) : (pairFiber c b y x).card ≤ μ := by
    simpa only [pairFiber,and_comm] using hcap x y
  let W := weak b c (d+r) ∪ weak c b (d+r)
  let G := (univ : Finset E) \ W
  have hW : W.card ≤ 2*(μ*(d+r)*n) := by
    have hB := (weak_bound b c μ (d+r) hcap).trans (Nat.mul_le_mul_left _ hb)
    have hC := (weak_bound c b μ (d+r) hcap').trans (Nat.mul_le_mul_left _ hc)
    exact (card_union_le _ _).trans (by omega)
  have hG : Fintype.card E ≤ 2*G.card := by
    have h := card_sdiff_add_card_eq_card (s := W) (t := univ) (subset_univ _)
    change G.card + W.card = Fintype.card E at h
    omega
  let P := (Fin r ↪ B) × (Fin r ↪ C)
  let choices (e : E) : Finset P := rosters (nbr c b (c e)) r ×ˢ rosters (nbr b c (b e)) r
  have hchoose (e : E) (he : e ∈ G) : d^(r+r) ≤ (choices e).card := by
    have he' : d+r ≤ (nbr b c (b e)).card ∧ d+r ≤ (nbr c b (c e)).card := by
      simpa only [G,W,mem_sdiff,mem_univ,true_and,mem_union,weak,mem_filter,not_or,not_lt] using he
    have lb {k : ℕ} (hk : d+r ≤ k) : d^r ≤ k.descFactorial r :=
      (Nat.pow_le_pow_left (by omega : d ≤ k+1-r) r).trans (k.pow_sub_le_descFactorial r)
    rw [pow_add,show (choices e).card = _ from card_product ..,roster_card,roster_card]
    exact Nat.mul_le_mul (lb he'.2) (lb he'.1)
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < G.card by omega)
  obtain ⟨p,hp⟩ := card_pos.mp (lt_of_lt_of_le (pow_pos hd (r+r)) (hchoose e he))
  have : Nonempty P := ⟨p⟩
  let rel e p := p ∈ choices e
  let pool (p : P) := G.bipartiteBelow rel p
  obtain ⟨u,_,hum⟩ := exists_max_image univ (fun p ↦ (pool p).card) univ_nonempty
  have hdbl : G.card * d^(r+r) ≤ Fintype.card P * (pool u).card := by
    apply card_mul_le_card_mul (t := univ) rel _ (fun p _ ↦ hum p (mem_univ _))
    intro a ha
    simpa [rel,bipartiteAbove] using hchoose a ha
  have hP : Fintype.card P ≤ n^(r+r) := by
    simp only [P,Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_fin,pow_add]
    exact Nat.mul_le_mul ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hb r))
      ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left hc r))
  refine ⟨u.1,u.2,pool u,?_,?_⟩
  · calc
      _ ≤ (2*G.card) * d^(r+r) := Nat.mul_le_mul_right _ hG
      _ = 2*(G.card*d^(r+r)) := mul_assoc ..
      _ ≤ _ := Nat.mul_le_mul_left _ (hdbl.trans (Nat.mul_le_mul_right _ hP))
  · intro x hx
    have hmem : u ∈ choices x := (mem_filter.mp hx).2
    obtain ⟨h1,h2⟩ := mem_product.mp hmem
    exact ⟨captured_of_roster b c _ _ h2,captured_of_roster c b _ _ h1⟩

/-- Uniform positive density `1/densityLoss μ D r` for input density at least `1/D`. -/
def densityLoss (μ D r : ℕ) := 2*D*(16*μ*D)^(r+r)

/-- Density version of `select`. The only largeness threshold `8μD(r+1)` depends
on the input density, codegree cap, and roster length, not on the family of marks. -/
theorem select_dense [Fintype B] [Fintype C] (b : E → B) (c : E → C) (μ D n r : ℕ)
    (hb : Fintype.card B ≤ n) (hc : Fintype.card C ≤ n)
    (hcap : ∀ x y, (pairFiber b c x y).card ≤ μ) (hμ : 0 < μ) (hD : 0 < D)
    (hden : n^2 ≤ D*Fintype.card E) (hlarge : (r+1)*(8*μ*D) ≤ n) :
    ∃ (s : Fin r ↪ B) (t : Fin r ↪ C) (H : Finset E), n^2 ≤ densityLoss μ D r * H.card ∧
      ∀ e ∈ H, Captured b c (b e) t ∧ Captured c b (c e) s := by
  let k := 8*μ*D
  let d := n/k
  have hk : 0 < k := by dsimp [k]; positivity
  have hr : r+1 ≤ d := (Nat.le_div_iff_mul_le hk).mpr hlarge
  have hd : 0 < d := by omega
  have hdk : d*k ≤ n := Nat.div_mul_le_self ..
  have hn : 0 < n := lt_of_lt_of_le (Nat.mul_pos hd hk) hdk
  have hm : 0 < Fintype.card E := by
    by_contra! Hz
    have hz := Nat.eq_zero_of_le_zero Hz
    simp [hz,hn.ne'] at hden
  have hnt : n ≤ 16*μ*D*d := by
    have a : n < (d+1)*k := (Nat.div_lt_iff_lt_mul hk).mp (lt_add_one d)
    have f : (d+1)*k ≤ (d+d)*k := Nat.mul_le_mul_right k (by omega)
    calc n ≤ (d+d)*k := a.le.trans f
         _ = _ := by dsimp [k]; ring
  have ht : 4*(μ*(d+r)*n) ≤ Fintype.card E := by
    apply Nat.le_of_mul_le_mul_left _ hD
    calc
      D*(4*(μ*(d+r)*n)) ≤ D*(4*(μ*(d+d)*n)) := by gcongr; omega
      _ = (d*k)*n := by dsimp [k]; ring
      _ ≤ n^2 := by simpa only [pow_two] using Nat.mul_le_mul_right n hdk
      _ ≤ _ := hden
  obtain ⟨s,t,H,hH,hcapH⟩ := select b c μ n d r hb hc hcap hd hm ht
  refine ⟨s,t,H,?_,hcapH⟩
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hd (r+r))
  calc
    n^2*d^(r+r) ≤ (D*Fintype.card E)*d^(r+r) := Nat.mul_le_mul_right _ hden
    _ = D*(Fintype.card E*d^(r+r)) := mul_assoc ..
    _ ≤ D*(2*(n^(r+r)*H.card)) := Nat.mul_le_mul_left D hH
    _ ≤ D*(2*((16*μ*D*d)^(r+r)*H.card)) := by gcongr
    _ = _ := by rw [mul_pow]; dsimp [densityLoss]; ring

end Erdos104.SevenSeeds
