import Submission.Light.PLTail
import Submission.Light.PLAlign
import Submission.Light.PLPorts

/-! # A dense path core forces the full oriented target

The only quantitative tree-count inputs here are the number of suffixes and
of references with one pinned vertex. No shorter path cap is used. -/
namespace PP.PL
open Finset
noncomputable section
open Classical

variable {X V : Type} [Fintype V] {G : SimpleGraph V} {T U : Page} {col : V → Bool} {t : ℕ} {b : Bool}

local instance pathCoreFunDecEq (j : ℕ) : DecidableEq (Fin j → V) := fun _ _ => propDecidable _

def suffix (j a : ℕ) (p : X → ℕ → V) (x : X) (i : Fin (j-a)) := p x (a+1+i)

/-- A fibre of the fixed suffix and the *actual* connector has at most D^a
members (a=0 or 1). For mismatch the forgotten v₀ is a neighbour of the
actual connector v₁, not an arbitrary vertex. -/
private theorem paths_per_key (S : Finset X) (p : X→ℕ→V) {j a D : ℕ}
    (ha : a≤1) (hj : a+1≤j) (deg : ∀ v, G.degree v≤D)
    (edge : ∀ x∈S, ∀ i < j, G.Adj (p x i) (p x (i+1)))
    (faithful : ∀ x∈S, ∀ y∈S, (∀ i≤j, p x i=p y i) → x=y)
    (q : Fin (j-a)→V) (v : V) :
    (slice (slice S (suffix j a p) q) (fun x => p x a) v).card ≤ D^a := by
  let F := slice (slice S (suffix j a p) q) (fun x => p x a) v
  have parts x (hx : x∈F) : x∈S ∧ p x a=v ∧ ∀ k : Fin (j-a), p x (a+1+k)=q k := by
    obtain ⟨h1,h2⟩ := mem_slice.mp hx; obtain ⟨h3,h4⟩ := mem_slice.mp h1
    exact ⟨h3,h2,fun k => congrFun h4 k⟩
  have inject (x) (hx : x∈F) (y) (hy : y∈F) (h0 : a≠0 → p x 0=p y 0) : x=y := by
    apply faithful _ (parts x hx).1 _ (parts y hy).1
    intro i hi; by_cases he : i=a
    · subst i; exact (parts x hx).2.1.trans (parts y hy).2.1.symm
    by_cases h : a < i
    · let k : Fin (j-a) := ⟨i-(a+1),by omega⟩
      have heq := ((parts x hx).2.2 k).trans ((parts y hy).2.2 k).symm
      simpa only [k,Nat.add_sub_of_le h] using heq
    · rw [show i=0 by omega]; exact h0 (by omega)
  change F.card≤D^a
  rcases Nat.eq_zero_or_pos a with hz|hp
  · rw [hz,pow_zero]; exact card_le_one.mpr fun x hx y hy => inject _ hx _ hy fun e => (e hz).elim
  have he : a=1 := by omega
  rw [he,pow_one]; apply le_trans _ (deg v); rw [← G.card_neighborFinset_eq_degree]
  apply card_le_card_of_injOn (fun x => p x 0)
  · intro x hx; have h := (edge x (parts x hx).1 0 (by omega)).symm
    have hh : p x 1=v := he ▸ (parts x hx).2.1
    exact (G.mem_neighborFinset ..).mpr (hh ▸ h)
  · intro x hx y hy h; exact inject _ hx _ hy fun _ => h

/-- Both matching-colour and mismatch rows of §5. The restored segment is
supplied by the PR movable-end device, with the specified deficits a and
l-j-a. All other steps (choice of actual connectors, orientation, avoiding
the far end, extension to Fits) are performed here. -/
theorem Tail.force_path (D : Tail T U) (hk : 0<T.k) (hc : Proper G col)
    {j n d K q : ℕ} {head : Bool} (row : Alignment j D.l head (flipN (depth T (.hub D.g)) b))
    (S : Finset X) (p : X → ℕ → V)
    (deg : ∀ v, G.degree v≤K*d) (hn : 0<n) (hd : 0<d)
    (mass : n*d^j ≤ q*S.card)
    (edge : ∀ x∈S, ∀ i < j, G.Adj (p x i) (p x (i+1)))
    (simple : ∀ x∈S, ∀ s≤j, ∀ i≤j, p x s=p x i → s=i)
    (faithful : ∀ x∈S, ∀ y∈S, (∀ i≤j, p x i=p y i) → x=y)
    (shade : ∀ x∈S, ∀ i≤j, col (p x i)=flipN i (if row.reverse then flipN j head else head))
    (cont : (S.image (suffix j row.shift p)).card ≤ n*(K*d)^(j-row.shift-1))
    (bad : Finset V) (rare : 2*q*K^j*bad.card ≤ n)
    (pinned : ∀ z∈bad, (slice S (fun x => p x (row.shift+1)) z).card ≤ (K*d)^j)
    (good : ∀ z, col z= !(flipN (depth T (.hub D.g)) b) → z∉bad →
      GoodPort U D.g t (2*q*K^(j-row.shift-1+row.shift)) 1 d G z)
    (restore : ∀ x∈S, ∀ F : Finset V, F.card ≤ t*(D.A.card+T.vertices.card)+D.A.card →
      Nonempty (Segment G D.l (p x row.shift) (p x (j-((D.l-j-row.shift)%2))) F)) :
    Oriented T t G col b := by
  let a := row.shift
  let e := j-((D.l-j-a)%2)
  have he : e≤j := Nat.sub_le ..
  have hrow : a+1<e := row.distinct
  let π := suffix j a p
  let key (x : X) := p x a
  let z (q : Fin (j-a) → V) := q ⟨0,by omega⟩
  let y (q : Fin (j-a) → V) := q ⟨e-(a+1),by omega⟩
  have zp (x) : z (π x)=p x (a+1) := by simp [z,π,suffix]
  have yp (x) : y (π x)=p x e := by simp [y,π,suffix,Nat.add_sub_of_le hrow.le]
  have hj : j-a-1+a+1=j := by omega
  apply force_one (J := 1) (U := U) (g := D.g) (t := t) (a := j-a-1) (r := a) (K := K) (q := q) S π key z bad (fun i => {y i}) hn hd (by simpa only [hj] using mass) cont
  · exact fun q _ v _ => paths_per_key S p row.small (by omega) deg edge faithful q v
  · intro v hv; simpa [Function.comp_def,zp,hj] using pinned v hv
  · rwa [hj]
  · intro x hx; rw [zp]; exact (edge x hx a (by omega)).symm
  · intro i hi; obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    simp only [mem_singleton,zp,yp,card_singleton,le_refl,and_true]
    intro heq; exact Nat.ne_of_lt hrow (simple x hx _ (by omega) _ he heq)
  · intro i hi hb'; obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    apply good _ _ hb'
    rw [zp,shade x hx _ (by omega),flipN_succ]; exact congrArg Bool.not row.hub
  · intro i hi f hf hcut hav
    apply D.glue hk hc f hf (y i)
    · intro j x hx; exact fun e => hav j x hx (mem_singleton.mpr e)
    · intro r; obtain ⟨x,hx,hπ,hk'⟩ := (hcut r).2
      rw [← hk']; exact (shade x hx a (by omega)).trans row.hub
    · intro r F hF; obtain ⟨x,hx,hπ,hk'⟩ := (hcut r).2
      rw [← hk',← hπ,yp]; exact restore x hx F hF

end
end PP.PL
