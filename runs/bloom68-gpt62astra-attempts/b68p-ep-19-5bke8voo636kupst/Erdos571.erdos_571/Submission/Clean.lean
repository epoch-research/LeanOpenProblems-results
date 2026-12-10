import Submission.HeavyCore
import Submission.RichRoutes

/-! # Pruning paths by short subsegments

A path family is refined one interval at a time, in order of increasing length. If a
new interval has too many possible segments over some endpoints, all the segments of
its overfull fibers form a heavy family. Shorter intervals have already been treated.
The heavy-path estimate and the bound on extensions of each segment allow us to discard
these fibers at a cost of at most half the long paths (with a new fixed threshold).
-/

namespace TuranReal
open Finset Vec Fintype

theorem heavy_estimate (F : Shape) (h : ℕ) : HeavyEstimate F h := by
  intro j hj hj' K D U
  obtain ⟨M, embed⟩ := rich_routes F h j hj hj'
  obtain ⟨L, hDL, rich⟩ := heavy_core F j M K D U hj
  refine ⟨L, hDL, ?_⟩
  intro V _ G _ d hn hd hmax no A hp hw hs hdense
  by_contra! hm
  exact no (embed V G (rich V G d hn hd hmax A hp hw hs hdense hm))

namespace Cleaning
open scoped Classical
variable {V : Type} {l j : ℕ}

private theorem fiber_mono {A B : Finset (Vec V j)} (h : A ⊆ B) (x y : V) :
    fiber A x y ⊆ fiber B x y := filter_subset_filter _ h

private theorem bounded_mono {A B : Finset (Vec V l)} {s m L L' : ℕ}
    (h : A ⊆ B) (hL : L ≤ L') (hB : Bounded B s m L) : Bounded A s m L' :=
  fun x y => (card_le_card (fiber_mono (image_mono _ h) x y)).trans ((hB x y).trans hL)

private theorem bounded_segment {S : Finset (Vec V l)} {A : Finset (Vec V j)} {s i m D : ℕ}
    (hA : A ⊆ S.image (seg s j)) (hij : i + m ≤ j) (h : Bounded S (s+i) m D) :
    Bounded A i m D := by
  intro x y
  refine (card_le_card (fiber_mono (show A.image (seg i m) ⊆ S.image (seg (s+i) m) from ?_) x y)).trans
    (h x y)
  intro p hp
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
  obtain ⟨r, hr, rfl⟩ := mem_image.mp (hA hq)
  rw [seg_seg _ _ _ _ _ hij]
  exact mem_image_of_mem _ hr

private theorem partite_segment {S : Finset (Vec V l)} {A : Finset (Vec V j)} {s : ℕ}
    (hs : s+j ≤ l) (h : A ⊆ S.image (seg s j)) (hp : Partite S) : Partite A := by
  intro p hp' q hq i k hik
  obtain ⟨p', h₁, rfl⟩ := mem_image.mp (h hp')
  obtain ⟨q', h₂, rfl⟩ := mem_image.mp (h hq)
  let u : Fin (l+1) := ⟨s+i, by have := i.isLt; omega⟩
  let v : Fin (l+1) := ⟨s+k, by have := k.isLt; omega⟩
  have huv : u ≠ v := by
    intro he; apply hik; apply Fin.ext
    have he' := congrArg Fin.val he
    dsimp [u,v] at he'; omega
  change atN p' u.val ≠ atN q' v.val
  simpa only [atN_val] using hp p' h₁ q' h₂ u v huv

private theorem bounded_one (S : Finset (Vec V l)) (s : ℕ) : Bounded S s 1 1 := by
  intro x y
  rw [Finset.card_le_one]
  intro p hp q hq
  have hp' := (mem_filter.mp hp).2
  have hq' := (mem_filter.mp hq).2
  change atN p 0 = x ∧ atN p 1 = y at hp'
  change atN q 0 = x ∧ atN q 1 = y at hq'
  funext i
  rw [← atN_val p i, ← atN_val q i]
  rcases (show i.val = 0 ∨ i.val = 1 by have := i.isLt; omega) with e | e
  · rw [e, hp'.1, hq'.1]
  · rw [e, hp'.2, hq'.2]

private def Supply (F : Shape) (h K : ℕ) (Req : ℕ → ℕ → Prop) : Prop :=
  ∃ B D d₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
    0 < card V → d₀ ≤ d → (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) → ¬ Routes F h G →
    ∃ S : Finset (Vec V (h+3)), Partite S ∧ (∀ p ∈ S, Walk G p) ∧
      card V*d^(h+3) ≤ B*S.card ∧ ∀ s m, 0 < m → s+m ≤ h+3 → Req s m → Bounded S s m D

variable {F : Shape} {h K : ℕ} {Req Req' : ℕ → ℕ → Prop}

private theorem supply_mono (hs : Supply F h K Req)
    (hw : ∀ s m, 0 < m → s+m ≤ h+3 → Req' s m → Req s m) : Supply F h K Req' := by
  obtain ⟨B,D,d₀,sup⟩ := hs
  refine ⟨B,D,d₀,?_⟩
  intro V _ G _ d hn hd hm hM hfree
  obtain ⟨S,hp,hh,hc,hb⟩ := sup V G d hn hd hm hM hfree
  exact ⟨S,hp,hh,hc,fun s m hm hf hy => hb s m hm hf (hw s m hm hf hy)⟩

private theorem supply_one (F : Shape) (h K : ℕ) : Supply F h K (fun _ m => m ≤ 1) := by
  obtain ⟨B,d₀,_,sup⟩ := partite_supply (h+3)
  refine ⟨B,1,d₀,?_⟩
  intro V _ G _ d hn hd hm hM hfree
  obtain ⟨S,hp,hh,hc⟩ := sup V G d hd hm
  refine ⟨S,hp,hh,hc,?_⟩
  intro s m hm hf hy
  obtain rfl : m = 1 := by omega
  exact bounded_one S s

private theorem supply_add (he : HeavyEstimate F h) (hsup : Supply F h K Req) {s j : ℕ}
    (hj₁ : 2 ≤ j) (hj₂ : j ≤ h+1) (hs : s+j ≤ h+3)
    (smaller : ∀ i m, 0 < m → m < j → i+m ≤ j → Req (s+i) m) :
    Supply F h K (fun i m => Req i m ∨ i=s ∧ m=j) := by
  classical
  let l := h+3
  obtain ⟨B,D,d₀,sup⟩ := hsup
  let U := 2*B*K^(l-j)
  obtain ⟨L,hDL,heavy⟩ := he j hj₁ hj₂ K D U
  refine ⟨2*B,L,max L d₀,?_⟩
  intro V _ G _ d hn hd hmin hmax hfree
  obtain ⟨S,hpart,hwalk,hsize,bds⟩ := sup V G d hn ((le_max_right ..).trans hd) hmin hmax hfree
  let R := S.image (seg s j)
  let A := R.filter (fun p => L < (fiber R (atN p 0) (atN p j)).card)
  have sub : A ⊆ R := filter_subset ..
  have hp := partite_segment hs sub hpart
  have hw : ∀ p ∈ A, Walk G p := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp (sub hp)
    exact walk_seg (hwalk q hq) hs
  have hsmall : Smaller A D := by
    intro i m hm hm' hij
    exact bounded_segment sub hij (bds (s+i) m hm (by omega) (smaller i m hm hm' hij))
  have hbig (p) (hp : p ∈ A) : L < (fiber A (atN p 0) (atN p j)).card := by
    have h₁ := (mem_filter.mp hp).2
    refine lt_of_lt_of_le h₁ (card_le_card ?_)
    intro q hq
    obtain ⟨hq',hq₁,hq₂⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hq', by rwa [hq₁,hq₂]⟩, hq₁,hq₂⟩
  have few := heavy V G d hn ((le_max_left ..).trans hd) hmax hfree A hp hw hsmall hbig
  let Bad := S.filter (fun p => seg s j p ∈ A)
  have hb : Bad.card ≤ (K*d)^(l-j)*A.card := by
    apply (card_le_mul_card_image (f := seg s j) Bad ((K*d)^(l-j)) ?_).trans
      (Nat.mul_le_mul_left _ (card_le_card ?_))
    · intro q _
      apply extension_count hmax hs q
      · intro p hp
        exact hwalk p (mem_filter.mp (mem_filter.mp hp).1).1
      · intro p hp; exact (mem_filter.mp hp).2
    · intro q hq
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      exact (mem_filter.mp hp).2
  have loss : 2*B*Bad.card ≤ card V*d^l := calc
    _ ≤ 2*B*((K*d)^(l-j)*A.card) := Nat.mul_le_mul_left _ hb
    _ = (U*A.card)*d^(l-j) := by dsimp only [U]; rw [mul_pow]; ac_rfl
    _ ≤ (card V*d^j)*d^(l-j) := Nat.mul_le_mul_right _ few.le
    _ = _ := by rw [Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le (show j ≤ l by dsimp only [l]; omega)]
  let T := S \ Bad
  have hTS : T ⊆ S := sdiff_subset
  have hct : T.card + Bad.card = S.card := card_sdiff_add_card_eq_card (filter_subset ..)
  refine ⟨T, (fun p hp q hq => hpart p (hTS hp) q (hTS hq)),
    fun p hp => hwalk p (hTS hp), ?_, ?_⟩
  · change card V*d^l ≤ _ at hsize ⊢
    rw [← hct, mul_add] at hsize
    simp only [Nat.mul_assoc] at loss ⊢
    omega
  · intro i m hm hfit hreq
    obtain (hr | ⟨rfl,rfl⟩) := hreq
    · exact bounded_mono hTS hDL (bds _ _ hm hfit hr)
    · intro x y
      have sub' := fiber_mono (image_mono (seg i m) hTS) x y
      by_cases h : (fiber R x y).card ≤ L
      · exact (card_le_card sub').trans h
      · have hnil : fiber (T.image (seg i m)) x y = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro q hq
          obtain ⟨hq',hqx,hqy⟩ := mem_filter.mp hq
          obtain ⟨p,hp,rfl⟩ := mem_image.mp hq'
          have he : seg i m p ∈ A := mem_filter.mpr ⟨mem_image_of_mem _ (hTS hp),
            by rw [hqx,hqy]; exact Nat.lt_of_not_ge h⟩
          exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hTS hp,he⟩)
        simp [hnil]

private theorem supply_length (he : HeavyEstimate F h) (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ h+1)
    (hs : Supply F h K (fun _ m => m < j)) : Supply F h K (fun _ m => m ≤ j) := by
  have go (t : ℕ) : Supply F h K (fun i m => m < j ∨ m=j ∧ i<t) := by
    induction t with
    | zero => exact supply_mono hs (by intro i m _ _ hy; simpa using hy)
    | succ t ih =>
      by_cases fit : t+j ≤ h+3
      · have hn := supply_add he ih hj hj' fit (fun i m hm hm' _ => Or.inl hm')
        apply supply_mono hn
        intro i m _ _ hy
        rcases hy with hj | ⟨rfl,hit⟩
        · exact Or.inl (Or.inl hj)
        · by_cases h' : i<t
          · exact Or.inl (Or.inr ⟨rfl,h'⟩)
          · exact Or.inr ⟨by omega,rfl⟩
      · apply supply_mono ih
        intro i m _ hfit hy
        rcases hy with hj | ⟨rfl,hit⟩
        · exact Or.inl hj
        · exact Or.inr ⟨rfl,by omega⟩
  apply supply_mono (go (h+4))
  intro i m hm hf hy
  exact (lt_or_eq_of_le hy).imp_right (fun he => ⟨he,by omega⟩)

private theorem supply_every (F : Shape) (h K : ℕ) (he : HeavyEstimate F h) :
    ∀ k, k ≤ h → Supply F h K (fun _ m => m ≤ k+1) := by
  intro k
  induction k with
  | zero => exact fun _ => supply_one F h K
  | succ k ih =>
    intro hk
    apply supply_length he _ (by omega) (by omega)
    exact supply_mono (ih (by omega)) (by intro _ _ _ _ h; omega)

end Cleaning

open Cleaning in
theorem clean_supply (F : Shape) (h : ℕ) : CleanSupply F h := by
  intro K
  obtain ⟨B,D,d₀,sup⟩ := supply_every F h K (heavy_estimate F h) h le_rfl
  refine ⟨B,D,d₀,?_⟩
  intro V _ G _ d hn hd hmin hmax no
  obtain ⟨S,hp,hw,hc,hb⟩ := sup V G d hn hd hmin hmax no
  exact ⟨S,hp,hw,hc,fun s m hm hm' hfit => hb s m hm hfit hm'⟩

end TuranReal
