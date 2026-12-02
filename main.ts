import{readFileSync as read,writeFileSync as write,readdirSync as ls,mkdirSync as mkdir}from'node:fs';
const I=process.env.MAKEFUN_INPUT_DIR||'/input',O=process.env.MAKEFUN_OUTPUT_DIR||'/output';
const fail=e=>{throw e},capture=f=>{try{return f()}catch(e){return{e}}},unwrap=v=>v?.e?fail(v.e):v;
const scalar=v=>Array.isArray(v)?fail('#VALUE!'):unwrap(v);
const num=v=>{v=scalar(v);if(v===null)return 0;if(typeof v!=='string')return +v;let s=v.trim();if(!/^[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:e[+-]?\d+)?%?$/i.test(s))fail('#VALUE!');return s.endsWith('%')?+s.slice(0,-1)/100:+s};
const text=v=>{v=scalar(v);return v===null?'':typeof v==='number'?String(+v.toPrecision(15)):typeof v==='boolean'?(v?'TRUE':'FALSE'):v};
const bool=v=>{v=scalar(v);if(typeof v==='string'){if(!/^(true|false)$/i.test(v))fail('#VALUE!');return v.toLowerCase()==='true'}return !!v};
const finite=v=>Number.isFinite(v)?v:fail('#NUM!');
const cmp=(a,b)=>{a=scalar(a);b=scalar(b);if(a===null)a=typeof b==='string'?'':typeof b==='boolean'?false:0;if(b===null)b=typeof a==='string'?'':typeof a==='boolean'?false:0;let rank=v=>typeof v==='number'?0:typeof v==='string'?1:2;return rank(a)!==rank(b)?Math.sign(rank(a)-rank(b)):(typeof a==='string'&&(a=a.toLowerCase(),b=b.toLowerCase()),a<b?-1:a>b?1:0)};
const coord=s=>[s.charCodeAt(0)-65,+s.slice(1)];
function rectangle(a){let [x,y]=coord(a[1]),[u,v]=coord(a[2]||a[1]);return[Math.min(x,u),Math.min(y,v),Math.max(x,u),Math.max(y,v)]}
function refs(a){let [x,y,u,v]=rectangle(a),r=[];for(let j=y;j<=v;j++)for(let i=x;i<=u;i++)r.push(String.fromCharCode(65+i)+j);return r}
const precedence={'=':1,'<>':1,'<':1,'>':1,'<=':1,'>=':1,'&':2,'+':3,'-':3,'*':4,'/':4,'^':5};
function parse(s){let t=s.match(/"(?:[^"]|"")*"|\d+(?:\.\d+)?|\$?[A-Za-z]+\$?\d*|<>|<=|>=|[^\s]/g)||[],i=0;
function expr(p=0){let c=t[i++],a;if(c==='+'||c==='-')a=['un',c,expr(7)];else if(c==='('){a=expr();i++}else if(c[0]==='"')a=['lit',c.slice(1,-1).replaceAll('""','"')];else if(/^\d/.test(c))a=['lit',+c];else{c=c.replaceAll('$','').toUpperCase();if(t[i]==='('){i++;let args=[];if(t[i]!==')')do{args.push(expr())}while(t[i++ ]===',');else i++;a=['call',c,args]}else if(/^[A-Z]\d+$/.test(c)){a=['ref',c];if(t[i]===':'){i++;a.push(t[i++].replaceAll('$','').toUpperCase())}}else a=c==='TRUE'||c==='FALSE'?['lit',c==='TRUE']:['name']}
while(i<t.length){c=t[i];if(c==='%'&&6>=p){i++;a=['un','%',a];continue}let q=precedence[c];if(!q||q<p)break;i++;a=['op',c,a,expr(q+1)]}return a}return expr()}
function workbook(source){let cells=new Map,asts=new Map,cache=new Map,cycles=new Set,done=new Set,stack=[];
for(let l of source.trimEnd().split('\n')){let k=l.indexOf('\t');if(k<0)continue;let r=l.slice(0,k),s=l.slice(k+1);if(s[0]==='=')asts.set(r,parse(s.slice(1)));else cells.set(r,s[0]==="'"?s.slice(1):s==='TRUE'?true:s==='FALSE'?false:/^-?\d+(\.\d+)?$/.test(s)?+s:s)}
function deps(a,r){if(a[0]==='ref')r.push(...refs(a));else if(a[0]==='call')a[2].forEach(x=>deps(x,r));else if(a[0]==='op'){deps(a[2],r);deps(a[3],r)}else if(a[0]==='un')deps(a[2],r)}
function visit(r){let k=stack.indexOf(r);if(k>=0){stack.slice(k).forEach(x=>cycles.add(x));return}if(done.has(r)||!asts.has(r))return;stack.push(r);let d=[];deps(asts.get(r),d);d.forEach(visit);stack.pop();done.add(r)}
asts.forEach((_,r)=>visit(r));
function cell(r){if(cycles.has(r))fail('#CIRC!');if(!asts.has(r))return cells.has(r)?cells.get(r):null;if(!cache.has(r))cache.set(r,capture(()=>ev(asts.get(r))));return unwrap(cache.get(r))}
function ev(a){let [k,n,b,c]=a;if(k==='lit')return n;if(k==='name')fail('#NAME?');if(k==='ref')return c||a.length>2?refs(a).map(r=>capture(()=>cell(r))):cell(n);
if(k==='un'){let v=scalar(ev(b));return n==='+'?v:n==='-'?-num(v):num(v)/100}
if(k==='op'){let x=scalar(ev(b)),y=scalar(ev(c));if(n==='&')return text(x)+text(y);if(precedence[n]===1){let d=cmp(x,y);return n==='='?d===0:n==='<>'?d!==0:n==='<'?d<0:n==='>'?d>0:n==='<='?d<=0:d>=0}x=num(x);y=num(y);if(n==='/'&&y===0||n==='^'&&x===0&&y<0)fail('#DIV/0!');if(n==='^'&&x===0&&y===0)fail('#NUM!');return finite(n==='+'?x+y:n==='-'?x-y:n==='*'?x*y:n==='/'?x/y:Math.pow(x,y))}
return call(n,b)}
function call(n,a){let z=a.length,v=i=>scalar(ev(a[i])),N=i=>num(v(i)),T=i=>Math.trunc(N(i)),range=i=>{if(a[i][0]!=='ref')fail('#VALUE!');return rectangle(a[i])},at=(x,y)=>cell(String.fromCharCode(65+x)+y),arity=(lo,hi=lo)=>{if(z<lo||z>hi)fail('#VALUE!')};
if(n==='IF'){arity(2,3);return bool(v(0))?v(1):z===3?v(2):false}
if(['SUM','AVERAGE','MIN','MAX','COUNT','CONCAT'].includes(n)){let ns=[],ss='';for(let b of a){let rr=b[0]==='ref';let values=rr?refs(b).map(r=>capture(()=>cell(r))):[capture(()=>ev(b))];for(let q of values){if(n==='COUNT'){if(rr?typeof q==='number':!capture(()=>num(q))?.e)ns.push(1);continue}q=unwrap(q);if(n==='CONCAT')ss+=text(q);else if(!rr||typeof q==='number')ns.push(num(q))}}if(n==='CONCAT')return ss;if(n==='COUNT')return ns.length;let sum=()=>finite(ns.reduce((x,y)=>x+y,0));return n==='SUM'?sum():n==='AVERAGE'?(ns.length?sum()/ns.length:fail('#DIV/0!')):ns.length?(n==='MIN'?Math.min(...ns):Math.max(...ns)):0}
if(n==='LEN'||n==='LEFT'||n==='RIGHT'){arity(1,n==='LEN'?1:2);let s=text(v(0));if(n==='LEN')return s.length;let k=z===2?T(1):1;if(k<0)fail('#VALUE!');return n==='LEFT'?s.slice(0,k):k?s.slice(-k):''}
if(n==='DATE'){arity(3);let y=T(0),m=T(1),d=T(2);if(y<1900||y>9999)fail('#NUM!');let s=(Date.UTC(y,m-1,d)-Date.UTC(1899,11,30))/86400000;return s>=61&&s<=2958465?s:fail('#NUM!')}
if(['YEAR','MONTH','DAY'].includes(n)){arity(1);let s=Math.floor(N(0));if(s<61||s>2958465)fail('#NUM!');let d=new Date(Date.UTC(1899,11,30)+s*86400000);return n==='YEAR'?d.getUTCFullYear():n==='MONTH'?d.getUTCMonth()+1:d.getUTCDate()}
if(n==='INDEX'){arity(2,3);let[x,y,u,w]=range(0),r=T(1),c=z===3?T(2):1;if(z===2&&y===w&&x<u){c=r;r=1}if(r<1||c<1)fail('#VALUE!');if(y+r-1>w||x+c-1>u)fail('#REF!');return at(x+c-1,y+r-1)}
if(n==='MATCH'||n==='VLOOKUP'){arity(n==='MATCH'?2:3,n==='MATCH'?3:4);let q=v(0);if(q===null)fail('#N/A');let[x,y,u,w]=range(1),col=n==='VLOOKUP'?T(2):1,type=n==='MATCH'?(z===3?Math.sign(T(2)):1):(z===4?+bool(v(3)):1);if(n==='VLOOKUP'){if(col<1)fail('#VALUE!');if(x+col-1>u)fail('#REF!')}else if(x<u&&y<w)fail('#N/A');let list=n==='MATCH'?refs(a[1]):Array.from({length:w-y+1},(_,i)=>String.fromCharCode(65+x)+(y+i)),found=-1;for(let i=0;i<list.length;i++){let t=capture(()=>cell(list[i]));if(t===null||t?.e||typeof t!==typeof q)continue;let d=cmp(t,q);if(type===0){if(d===0){found=i;break}}else{if(type>0?d>0:d<0)break;found=i}}if(found<0)fail('#N/A');return n==='MATCH'?found+1:at(x+col-1,y+found)}
fail('#NAME?')}
return [...asts.keys()].map(r=>{let v=capture(()=>cell(r));return r+'\t'+(v?.e?v.e:v===null?'0':typeof v==='string'?JSON.stringify(v):typeof v==='boolean'?(v?'TRUE':'FALSE'):Array.isArray(v)?'#VALUE!':String(v))+'\n'}).join('')}
for(let id of ls(I).sort()){mkdir(O+'/'+id,{recursive:true});write(O+'/'+id+'/values.txt',workbook(read(I+'/'+id+'/workbook.txt','utf8')))}
