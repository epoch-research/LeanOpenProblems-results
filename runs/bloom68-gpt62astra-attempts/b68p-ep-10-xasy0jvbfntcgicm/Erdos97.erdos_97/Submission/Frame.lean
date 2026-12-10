import FormalConjecturesUtil

/-! Coordinates `(u,v)` represent the complex number `u + i√3 v`. In this basis the
120-degree rotation and reflection in the real axis have rational matrices. -/
namespace Polygon97

noncomputable section

abbrev Pt := ℝ × ℝ

def cmul (a b : Pt) : Pt := (a.1*b.1-3*a.2*b.2, a.1*b.2+a.2*b.1)
def cj (a : Pt) : Pt := (a.1, -a.2)
def rot (r : Fin 3) (a : Pt) : Pt :=
  if r = 0 then a else if r = 1 then ((-a.1-3*a.2)/2, (a.1-a.2)/2)
  else ((-a.1+3*a.2)/2, (-a.1-a.2)/2)
def norm2 (a : Pt) : ℝ := a.1^2 + 3*a.2^2
def d2 (a b : Pt) : ℝ := (a.1-b.1)^2 + 3*(a.2-b.2)^2

abbrev Label := Fin 7 × Fin 8 × Bool × Fin 3

def site (g : Fin 8 → Pt) (q : Fin 7 → Pt) (a : Label) : Pt :=
  let p := cmul (q a.1) (g a.2.1)
  rot a.2.2.2 (if a.2.2.1 then cj p else p)

def leafIdx (l : Fin 6) : Fin 8 := ⟨l.val+2, by omega⟩
def parent (l : Fin 6) : Fin 8 := if l.val < 3 then 0 else 1

def other (l : Fin 6) : Fin 8 := if l.val < 3 then 1 else 0

def turn (l : Fin 6) : Fin 3 := if l.val % 3 = 2 then 2 else 1

def word : Fin 6 → Fin 6 := ![4,5,1,3,2,0]

structure Exact (g : Fin 8 → Pt) (q : Fin 7 → Pt) : Prop where
  gzero : g 0 = (1,0)
  leaf : ∀ l, d2 (g (leafIdx l)) (rot 1 (g (parent l))) = 3 * norm2 (g (leafIdx l))
  root : ∀ l, d2 (g (parent l)) (rot (turn l) (g (leafIdx l))) =
              d2 (g (parent l)) (rot 1 (g (other l)))
  prev : ∀ t : Fin 6, d2 (q t.succ) (rot 1 (q t.castSucc)) = 3 * norm2 (q t.succ)
  brace : ∀ t : Fin 6, let p := cmul (q 0) (g (leafIdx (word t)));
                         d2 (q t.succ) (rot 2 (cj p)) = 3 * norm2 p

def Near (a : Pt) (v : ℤ × ℤ) : Prop :=
  |(10^20 : ℝ)*a.1 - (v.1 : ℝ)| ≤ 2 ∧ |(10^20 : ℝ)*a.2 - (v.2 : ℝ)| ≤ 2

def gCode : Fin 8 → ℤ × ℤ := ![
(100000000000000000000, 0),
  (100112636388723456919, -112890845099210099),
  (99920159512463356519, 79671041350379144),
  (100079586318257246976, -79755764443511313),
  (99999957638417543903, 42361534602746),
  (100032930796934394900, -32994922207387358),
  (100192086950592262592, -192871394954334100),
  (100112594075205754118, -112848340124463954)]

def qCode : Fin 7 → ℤ × ℤ := ![
(99999237063457246943, 225526588586536757),
  (97823795690084814708, 2267317863609846307),
  (95238654025412134897, 4491244827351735375),
  (94348571545493559043, 5219620438477407212),
  (93280383810862111531, 6065162276838671682),
  (92596639433202472509, 6592320790330771976),
  (91189741978510960253, 7637880351309688498)]

end

end Polygon97
