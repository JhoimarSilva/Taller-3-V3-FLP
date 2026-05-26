#lang eopl

;;Santiago Nuñez - 2225625
;;Jhoimar Silva - 2177167

;;-------------------------------------------------------------------------------------

;;Definición BNF para las expresiones del lenguaje
;;  <programa>       ::= <expresion>
;;                      un-programa (exp)
;;  <expresion>    ::= <numero>
;;                     numero-lit (num)
;;                 ::= <identificador>
;;                      var-exp (id)
;;                 ::= (<expresion> <primitiva-binaria> <expresion>)
;;                      primapp-bin-exp (exp1 prim-binaria exp2)
;;                 ::= <primitiva-unaria> (<expresion>)
;;                     primapp-un-exp (prim-unaria exp)
;;                 ::= Si <expresion> entonces <expresion> sino <expresion> finSi
;;                     condicional-exp (test-exp true-exp false-exp)
;;                 ::= declarar (<identificador> = <expresion> (;)){ <expresion> }
;;                     variableLocal-exp(ids exps cuerpo)
;; 
;; <primitiva-binaria> := +
;;                     primitiva-suma
;;                     := ~
;;                     primitiva-resta
;;                     := /
;;                     primitiva-div
;;                     := *
;;                     primitiva-multi
;;                     := concat
;;                     primitiva-concat
;;
;; <primitiva-unaria> := longitud
;;                    primitiva-longitud
;;                    := add1
;;                    primitiva-add1
;;                    := sub1
;;                    primitiva-sub1
;;-------------------------------------------------------------------------------------