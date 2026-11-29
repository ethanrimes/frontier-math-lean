import Mathlib.Tactic.Ring

namespace FrontierMath.OeisA397524

/-- A monomial records the exponents of the three variables and its coefficient. -/
abbrev Monomial := Nat × Nat × Nat × Int

def monomialValue (x y z : Int) : Monomial → Int
  | (i, j, k, c) => c * x ^ i * y ^ j * z ^ k

/-- The monomials of the power 1, ordered by the decimal exponents of the family. -/
def powerOneTerms : List Monomial :=
  [(0, 0, 0, -855),
   (0, 0, 1, -1389),
   (0, 1, 0, -1951),
   (1, 0, 0, 94)]

theorem powerOneExpansion (x y z : Int) :
    (powerOneTerms.map (monomialValue x y z)).sum = (94 * x - 1951 * y - 1389 * z - 855) ^ 1 := by
  simp [powerOneTerms, monomialValue]
  ring

/-- The monomials of the power 2, ordered by the decimal exponents of the family. -/
def powerTwoTerms : List Monomial :=
  [(0, 0, 0, 731025),
   (0, 0, 1, 2375190),
   (0, 1, 0, 3336210),
   (0, 0, 2, 1929321),
   (0, 1, 1, 5419878),
   (0, 2, 0, 3806401),
   (1, 0, 0, -160740),
   (1, 0, 1, -261132),
   (1, 1, 0, -366788),
   (2, 0, 0, 8836)]

theorem powerTwoExpansion (x y z : Int) :
    (powerTwoTerms.map (monomialValue x y z)).sum = (94 * x - 1951 * y - 1389 * z - 855) ^ 2 := by
  simp [powerTwoTerms, monomialValue]
  ring

/-- The monomials of the power 3, ordered by the decimal exponents of the family. -/
def powerThreeTerms : List Monomial :=
  [(0, 0, 0, -625026375),
   (0, 0, 1, -3046181175),
   (0, 1, 0, -4278689325),
   (0, 0, 2, -4948708365),
   (0, 1, 1, -13901987070),
   (0, 0, 3, -2679826869),
   (0, 2, 0, -9763418565),
   (0, 1, 2, -11292315813),
   (0, 2, 1, -15861272967),
   (0, 3, 0, -7426288351),
   (1, 0, 0, 206149050),
   (1, 0, 1, 669803580),
   (1, 1, 0, 940811220),
   (1, 0, 2, 544068522),
   (1, 1, 1, 1528405596),
   (1, 2, 0, 1073405082),
   (2, 0, 0, -22664340),
   (2, 0, 1, -36819612),
   (2, 1, 0, -51717108),
   (3, 0, 0, 830584)]

theorem powerThreeExpansion (x y z : Int) :
    (powerThreeTerms.map (monomialValue x y z)).sum = (94 * x - 1951 * y - 1389 * z - 855) ^ 3 := by
  simp [powerThreeTerms, monomialValue]
  ring

/-- The monomials of the power 4, ordered by the decimal exponents of the family. -/
def powerFourTerms : List Monomial :=
  [(0, 0, 0, 534397550625),
   (0, 0, 1, 3472646539500),
   (0, 1, 0, 4877705830500),
   (0, 0, 2, 8462291304150),
   (0, 1, 1, 23772397889700),
   (0, 0, 3, 9165007891980),
   (0, 2, 0, 16695445746150),
   (0, 1, 2, 38619720080460),
   (0, 0, 4, 3722279521041),
   (0, 2, 1, 54245553547140),
   (0, 1, 3, 20913368885676),
   (0, 3, 0, 25397906160420),
   (0, 2, 2, 44062616302326),
   (0, 3, 1, 41260458078156),
   (0, 4, 0, 14488688572801),
   (1, 0, 0, -235009917000),
   (1, 0, 1, -1145364121800),
   (1, 1, 0, -1608787186200),
   (1, 0, 2, -1860714345240),
   (1, 1, 1, -5227147138320),
   (1, 0, 3, -1007614902744),
   (1, 2, 0, -3671045380440),
   (1, 1, 2, -4245910745688),
   (1, 2, 1, -5963838635592),
   (1, 3, 0, -2792284419976),
   (2, 0, 0, 38756021400),
   (2, 0, 1, 125923073040),
   (2, 1, 0, 176872509360),
   (2, 0, 2, 102284882136),
   (2, 1, 1, 287340252048),
   (2, 2, 0, 201800155416),
   (3, 0, 0, -2840597280),
   (3, 0, 1, -4614724704),
   (3, 1, 0, -6481877536),
   (4, 0, 0, 78074896)]

theorem powerFourExpansion (x y z : Int) :
    (powerFourTerms.map (monomialValue x y z)).sum = (94 * x - 1951 * y - 1389 * z - 855) ^ 4 := by
  simp [powerFourTerms, monomialValue]
  ring

end FrontierMath.OeisA397524
