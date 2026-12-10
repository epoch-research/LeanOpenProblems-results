import Submission.QuotaFamily
import Submission.PrefixGeometry

/-! # Uniform homogeneous-mask quota on native valued rows

A true additive projected position chart exists at every nonsingleton mask
with constant finite slopes in each role. No injectivity of offsets on true
sites or bound on prefix depths is assumed. For the representative quota it
suffices to count a submask on which only the vertical abscissa is injective.
-/

noncomputable section
namespace Erdos104.PrefixQuota
open Finset SmallChildren AdditiveFrames PrefixGeometry

private lemma separate {K : Type*} [AddCommGroup K] [Module ℚ K] (T : Finset K) :
    ∃ f : K →ₗ[ℚ] ℚ, Set.InjOn f (T:Set K) := by
  classical
  let P := (T ×ˢ T).filter (fun p ↦ p.1≠p.2)
  obtain ⟨f,hf⟩ := Module.exists_dual_forall_apply_ne_zero (K:=ℚ) (fun p : P ↦ p.val.1-p.val.2)
    (fun p ↦ sub_ne_zero.mpr (mem_filter.mp p.prop).2)
  refine ⟨f,fun x hx y hy h ↦ ?_⟩; by_contra hxy
  have hn := hf ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hxy⟩⟩
  exact hn (by simp only [map_sub,h,sub_self])

variable {F G E A B C : Type*} [Field F] [LinearOrderedCommGroupWithZero G]
    {v : Valuation F G} (D : PrefixGeometry.Data v E A B C)

abbrev roster (M : Finset E) : Roster A B C E := ⟨M,D.a,D.b,D.c⟩

def homo (S : Finset E) :=
    (∀ e∈S, ∀ f∈S, red v (D.sA (D.a e))=red v (D.sA (D.a f))) ∧
    (∀ e∈S, ∀ f∈S, red v (D.sB (D.b e))=red v (D.sB (D.b f)))

/-- An actual chart, on ANY submask, with an oriented projected sum. Equal
projected pairs imply equal genuine positions. Optionally a genuine vertical
section is enough to count representative rosters at this chart. -/
theorem chart [CharZero (K v)] {M : Finset E} (L : D.Atlas M) (ho : homo D M)
    (ht : ∀ e∈M,red v (D.sA (D.a e))≠red v (D.sB (D.b e))) :
    ∃ H : Chart (roster D M), H.split (roster D M) ∧
      ∀ c d, L.absc c=L.absc d → H.z c=H.z d := by
  classical
  let o := L.box.origin; have hm : o∈M := L.box.origin_mem
  let a := red v (D.sA (D.a o)); let b := red v (D.sB (D.b o)); have hne : a≠b := ht o hm
  obtain ⟨eq,pos⟩ := L.three_fixed hne (fun e he => ho.1 e he o hm) (fun e he => ho.2 e he o hm)
  let I := M.image fun e => L.iA (D.a e)
  let J := M.image fun e => -L.iB (D.b e)
  obtain ⟨π,hπ⟩ := separate (I ∪ J)
  let q : K v → ℝ := fun u => (π u : ℚ)
  have iq : Set.InjOn q (↑(I ∪ J):Set (K v)) := by
    intro u hu v hv h; apply hπ hu hv; change (π u:ℝ)=(π v:ℝ) at h; exact_mod_cast h
  let H : Chart (roster D M) := ⟨fun i => q (L.iA i),fun j => q (-L.iB j),fun k => q ((b-a)*L.absc k),by
    intro e he; change (π _ : ℝ) + (π _ : ℝ) = (π _ : ℝ); exact_mod_cast (π.map_add _ _).symm.trans (congrArg π (eq e he))⟩
  refine ⟨H,?_,fun c d e => congrArg (fun r => q ((b-a)*r)) e⟩
  intro p hp
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
  apply lt_of_le_of_lt _ (card_lt_card (L.child_ssubset (L.box.pos f)))
  apply card_le_card
  intro e he; obtain ⟨he,h⟩ := mem_filter.mp he
  change e∈M at he; change f∈M at hf
  change (q (L.iA (D.a e)),q (-L.iB (D.b e)))=(q (L.iA (D.a f)),q (-L.iB (D.b f))) at h
  apply L.mem_child.mpr; refine ⟨he,(pos e he f hf).mpr ⟨?_,?_⟩⟩
  · exact iq (mem_union_left _ (mem_image_of_mem _ he)) (mem_union_left _ (mem_image_of_mem _ hf)) (congrArg Prod.fst h)
  · exact neg_inj.mp (iq (mem_union_right _ (mem_image_of_mem _ he)) (mem_union_right _ (mem_image_of_mem _ hf)) (congrArg Prod.snd h))

abbrev width [DecidableEq A] [DecidableEq B] [DecidableEq C] (S : Finset E) :=
  max (S.image D.a).card (max (S.image D.b).card (S.image D.c).card)

private theorem width_mono [DecidableEq A] [DecidableEq B] [DecidableEq C] {U S : Finset E} (h : U⊆S) :
    width D U ≤ width D S := by
  unfold width; exact max_le_max (card_le_card (image_mono _ h))
    (max_le_max (card_le_card (image_mono _ h)) (card_le_card (image_mono _ h)))

section family
variable {T : Type*} {F G E A B C : T→Type*} [∀t,Field (F t)] [∀t,LinearOrderedCommGroupWithZero (G t)]
    [∀t,DecidableEq (A t)] [∀t,DecidableEq (B t)] [∀t,DecidableEq (C t)] {v : ∀t,Valuation (F t) (G t)}
    [∀t,CharZero (K (v t))] (D : ∀t,PrefixGeometry.Data (v t) (E t) (A t) (B t) (C t)) (M : ∀t,Finset (E t))

/-- The three-fixed-direction estimate consumes exactly the vertical-section
quota on the native charts. It returns one monotone envelope, on TRUE marks
of every homogeneous submask in the input family. -/
theorem fixed_of_verticals {d : ℕ} (hd : 0<d) (cap : ∀t,Caps (roster (D t) (M t)) d)
    (hinj : ∀t, Set.InjOn (fun e => ((D t).z e,(D t).w e)) ↑(M t)) (hs : ∀t,(D t).Secants (M t))
    (ht : ∀t,∀e∈M t,red (v t) ((D t).sA ((D t).a e)) ≠ red (v t) ((D t).sB ((D t).b e)))
    (vert : ∀ j : ℕ, ∃N:ℕ, ∀t S, S⊆M t → ∀ L : (D t).Atlas S, ∀U⊆S,
      (∀e∈U,∀f∈U,L.absc ((D t).c e)=L.absc ((D t).c f) → (D t).c e=(D t).c f) →
        ∀n, N<n → width (D t) U ≤ n → j*U.card ≤ n^2) :
    ∃ Q : ℕ→ℕ, Monotone Q ∧ (∀ j,∃N:ℕ,∀n,N<n → j*Q n ≤ n^2) ∧
      ∀ t S, S⊆M t → homo (D t) S → ∀k,width (D t) S≤k → S.card ≤ Q k := by
  apply hereditary (P:=fun t => roster (D t) (M t)) hd cap (fun t => homo (D t))
  · intro t S h U hu; exact ⟨fun e he f hf => h.1 _ (hu he) _ (hu hf), fun e he f hf => h.2 _ (hu he) _ (hu hf)⟩
  · intro j; obtain ⟨N,hN⟩ := vert j; refine ⟨N+1,?_⟩
    intro t S hS hO hn hsize
    obtain ⟨L⟩ := (D t).split hn ((hinj t).mono (by exact_mod_cast hS)) ((hs t).mono (D t) hS)
    obtain ⟨H,hH,hC⟩ := chart (D t) L hO (fun _ he => ht _ _ (hS he))
    refine ⟨H,hH,?_⟩; intro U hU _ _ hcz
    apply hN t S hS L U hU _ _ hsize (width_mono (D t) hU)
    intro e he f hf hc; exact hcz (mem_image_of_mem _ he) (mem_image_of_mem _ hf) (hC _ _ hc)

/-- Alternatively, a uniform quota for real additive tags on a true
representative subroster suffices, with no vertical-section hypothesis. -/
theorem fixed_of_additive {d : ℕ} (hd : 0<d) (cap : ∀t,Caps (roster (D t) (M t)) d)
    (hinj : ∀t, Set.InjOn (fun e => ((D t).z e,(D t).w e)) ↑(M t)) (hs : ∀t,(D t).Secants (M t))
    (ht : ∀t,∀e∈M t,red (v t) ((D t).sA ((D t).a e)) ≠ red (v t) ((D t).sB ((D t).b e)))
    (reps : ∀ j : ℕ, ∃N:ℕ, ∀t S, S⊆M t → N ≤ width (D t) S → ∀H:Chart (roster (D t) S),
      (roster (D t) S).rep H.x H.y H.z j (width (D t) S)) :
    ∃ Q : ℕ→ℕ, Monotone Q ∧ (∀ j,∃N:ℕ,∀n,N<n → j*Q n ≤ n^2) ∧
      ∀ t S, S⊆M t → homo (D t) S → ∀k,width (D t) S≤k → S.card ≤ Q k := by
  apply hereditary (P:=fun t => roster (D t) (M t)) hd cap (fun t => homo (D t))
  · intro t S h U hu; exact ⟨fun e he f hf => h.1 _ (hu he) _ (hu hf), fun e he f hf => h.2 _ (hu he) _ (hu hf)⟩
  · intro j; obtain ⟨N,hN⟩ := reps j; refine ⟨N,?_⟩
    intro t S hS hO hn hsize
    obtain ⟨L⟩ := (D t).split hn ((hinj t).mono (by exact_mod_cast hS)) ((hs t).mono (D t) hS)
    obtain ⟨H,hH,_⟩ := chart (D t) L hO (fun _ he => ht _ _ (hS he))
    exact ⟨H,hH,hN t S hS hsize H⟩
end family
end Erdos104.PrefixQuota
