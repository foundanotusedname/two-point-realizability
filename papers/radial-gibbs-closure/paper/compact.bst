% Compact numerical references, in order of citation. MIT license.
ENTRY
  { author title journal year note booktitle pages volume number edition
    publisher address editor doi eprint archiveprefix url howpublished
    institution school series organization }
  {} {}
INTEGERS { pos count }
STRINGS { names }
FUNCTION {write.names}
{ 'names :=
  #1 'pos :=
  names num.names$ 'count :=
  { pos count > { #0 } { #1 } if$ }
  { pos #1 >
    { pos count =
       { " and " write$ }
       { ", " write$ }
      if$
    }
    'skip$ if$
    names pos "{f.~}{vv~}{ll}{, jj}" format.name$ write$
    pos #1 + 'pos :=
  }
  while$
}
FUNCTION {begin.list}
{ "\begin{thebibliography}{99}" write$ newline$ }
FUNCTION {end.list}
{ "\end{thebibliography}" write$ newline$ }
FUNCTION {item}
{ newline$ "\bibitem{" cite$ * "}" * write$ newline$
  author empty$
    { editor empty$ 'skip$ {editor write.names " (ed.). " write$} if$ }
    { author write.names ". " write$ }
  if$
  title empty$ 'skip$ {title add.period$ write$ " " write$} if$
  journal empty$ 'skip$ {"\emph{" journal * "}" * write$} if$
  booktitle empty$ 'skip$ {"In \emph{" booktitle * "}" * write$} if$
  series empty$ 'skip$ { " " series * write$ } if$
  volume empty$ 'skip$ { " \textbf{" volume * "}" * write$ } if$
  number empty$ 'skip$ {"(" number * ")" * write$} if$
  pages empty$ 'skip$ {", " pages * write$} if$
  edition empty$ 'skip$ {edition " edition. " * write$} if$
  publisher empty$ 'skip$ {" " publisher * write$} if$
  address empty$ 'skip$ {", " address * write$} if$
  school empty$ 'skip$ {school write$} if$
  institution empty$ 'skip$ {institution write$} if$
  howpublished empty$ 'skip$ {" " howpublished * write$} if$
  year empty$ 'skip$ {" (" year * ")." * write$} if$
  note empty$ 'skip$ {" " note * add.period$ write$} if$
  doi empty$ 'skip$ {" \href{https://doi.org/" doi * "}{doi:\nolinkurl{" * doi * "}}." * write$} if$
  eprint empty$ 'skip$ {" \href{https://arxiv.org/abs/" eprint * "}{arXiv:" * eprint * "}." * write$} if$
  url empty$ 'skip$ {" \url{" url * "}." * write$} if$
  newline$
}
FUNCTION {article} {item}
FUNCTION {book} {item}
FUNCTION {misc} {item}
FUNCTION {inbook} {item}
FUNCTION {incollection} {item}
FUNCTION {inproceedings} {item}
FUNCTION {unpublished} {item}
FUNCTION {techreport} {item}
FUNCTION {phdthesis} {item}
FUNCTION {proceedings} {item}
FUNCTION {default.type} {item}
READ
EXECUTE {begin.list}
ITERATE {call.type$}
EXECUTE {end.list}
